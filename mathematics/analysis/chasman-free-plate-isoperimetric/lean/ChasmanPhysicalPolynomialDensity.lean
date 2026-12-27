import ChasmanAngularCutoff
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MvPolynomial
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

def platePolyContinuousAlg (d:ℕ):PlatePoly d→ₐ[ℝ] C(Fin d→ℝ,ℝ):=
  MvPolynomial.aeval (fun i=>⟨fun x=>x i,continuous_apply i⟩)

lemma plate_poly_continuous_alg_eval {d:ℕ}(p:PlatePoly d)(x:Fin d→ℝ):
    platePolyContinuousAlg d p x=eval x p:=by
  induction p using MvPolynomial.induction_on with
  | C a =>unfold platePolyContinuousAlg;simp
  | add p q hp hq =>simp [hp,hq]
  | mul_X p i hp =>
    have E:platePolyContinuousAlg d (X i) x=x i:=by unfold platePolyContinuousAlg;simp
    simp only [map_mul,ContinuousMap.mul_apply,hp,E,eval_X]

lemma plate_polynomial_alg_separates (d:ℕ):(platePolyContinuousAlg d).range.SeparatesPoints:=by
  intro x y hxy
  have H:∃i:Fin d,x i≠y i:=by
    by_contra! hn;exact hxy (funext hn)
  obtain ⟨i,hi⟩:=H
  refine ⟨(fun x:Fin d→ℝ=>x i),?_,hi⟩
  refine ⟨platePolyContinuousAlg d (X i),(AlgHom.mem_range (platePolyContinuousAlg d)).mpr ⟨X i,rfl⟩,?_⟩
  funext z
  change platePolyContinuousAlg d (X i) z=z i
  rw [plate_poly_continuous_alg_eval,eval_X]

/-- Actual real multivariate polynomial approximation uniformly on the
compact closure of the physical unit ball. -/
theorem plate_polynomial_uniform_ball {d:ℕ}(g:(Fin d→ℝ)→ℝ)(hg:Continuous g)
    {δ:ℝ}(hδ:0<δ):
    ∃p:PlatePoly d,∀x∈actualOriginBall d,‖eval x p-g x‖<δ:=by
  obtain ⟨q,hq,hnear⟩:=ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (plate_polynomial_alg_separates d) ⟨g,hg⟩ (actual_originBall_bounded d).isCompact_closure hδ
  obtain ⟨p,hp⟩:=(AlgHom.mem_range (platePolyContinuousAlg d)).mp hq
  refine ⟨p,fun x hx=>?_⟩
  have H:=hnear x (subset_closure hx)
  change ‖q x-g x‖<δ at H
  rwa [←hp,plate_poly_continuous_alg_eval] at H

lemma plate_polynomial_ball_memLp {d:ℕ}(p:PlatePoly d):
    MemLp (fun x:Fin d→ℝ=>eval x p) 2 (volume.restrict (actualOriginBall d)):=by
  rw [actual_originBall_eq_radiusBall]
  exact plate_memLp_continuous_radiusBall (plate_poly_eval_smooth p).continuous

lemma plate_probe_ball_memLp {d:ℕ}(n:ℕ)(p:PlatePoly d):
    MemLp (plateAngularProbe n p) 2 (volume.restrict (actualOriginBall d)):=
  plate_test_function_memLp ((plate_angular_probe_smooth n p).of_le (by norm_num))

lemma plate_polynomial_cutoff_L2 {d:ℕ}(p:PlatePoly d):
    Tendsto (fun n:ℕ=>∫x in actualOriginBall d,(eval x p-plateAngularProbe n p x)^2) atTop (𝓝 0):=by
  let μ:=volume.restrict (actualOriginBall d)
  have hP:=plate_polynomial_ball_memLp p
  have hb(n:ℕ)(x:Fin d→ℝ):‖(eval x p-plateAngularProbe n p x)^2‖≤(eval x p)^2:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold plateAngularProbe
    rw [←one_sub_mul,mul_pow]
    have H:=plate_angular_cutoff_range n x
    have HH:(1-plateAngularCutoff n x)^2≤1:=pow_le_one₀ (by linarith only [H.2]) (by linarith only [H.1])
    exact (mul_le_mul_of_nonneg_right HH (sq_nonneg _)).trans_eq (one_mul _)
  have HL:∀ᵐx ∂μ,Tendsto (fun n=>(eval x p-plateAngularProbe n p x)^2) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [ae_restrict_mem (actual_originBall_measurable d)] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [plate_angular_cutoff_eventually_one x hx] with n hn
    simp [plateAngularProbe,hn]
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ) (fun x=>eval x p^2)
    (F:=fun n x=>(eval x p-plateAngularProbe n p x)^2) (f:=fun _=>0)
    (fun n=>(((plate_poly_eval_smooth p).continuous.sub (plate_angular_probe_smooth n p).continuous).pow 2).aestronglyMeasurable)
    hP.integrable_sq (fun n=>Eventually.of_forall (hb n)) HL
  simpa only [integral_zero] using H

lemma plate_three_L2_sum {X:Type*}[MeasurableSpace X](μ:Measure X){a b c:X→ℝ}
    (ha:MemLp a 2 μ)(hb:MemLp b 2 μ)(hc:MemLp c 2 μ):
    (∫x,(a x+b x+c x)^2 ∂μ)≤
      3*((∫x,a x^2 ∂μ)+(∫x,b x^2 ∂μ)+(∫x,c x^2 ∂μ)):=by
  have H:=integral_mono ((ha.add hb).add hc).integrable_sq
    (((ha.integrable_sq.add hb.integrable_sq).add hc.integrable_sq).const_mul 3)
    (fun x=>show (a x+b x+c x)^2≤3*(a x^2+b x^2+c x^2) by
      nlinarith only [sq_nonneg (a x-b x),sq_nonneg (b x-c x),sq_nonneg (a x-c x)])
  have E:(∫x,a x^2+b x^2+c x^2 ∂μ)=(∫x,a x^2 ∂μ)+(∫x,b x^2 ∂μ)+(∫x,c x^2 ∂μ):=by
    calc
      _=(∫x,a x^2+b x^2 ∂μ)+(∫x,c x^2 ∂μ):=integral_add (ha.integrable_sq.add hb.integrable_sq) hc.integrable_sq
      _=_:=by
        congr 1
        exact integral_add ha.integrable_sq hb.integrable_sq
  change (∫x,(a x+b x+c x)^2 ∂μ)≤∫x,3*(a x^2+b x^2+c x^2) ∂μ at H
  rw [integral_const_mul,E] at H
  exact H

/-- Density in actual L² of smooth compact radial cutoff times arbitrary
multivariate polynomial, on the literal physical open ball. -/
theorem plate_angular_probes_dense {d:ℕ}(F:(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d))){ε:ℝ}(hε:0<ε):
    ∃n:ℕ,∃p:PlatePoly d,
      (∫x in actualOriginBall d,(F x-plateAngularProbe n p x)^2)≤ε:=by
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  letI:μ.Regular:=inferInstance
  have hF':MemLp F (ENNReal.ofReal (2:ℝ)) μ:=by simpa using hF
  obtain ⟨g,_,hErr,hg,hgL⟩:=hF'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num) (show 0<ε/16 by positivity)
  have hgL':MemLp g 2 μ:=by simpa using hgL
  have hErr':(∫x,(F x-g x)^2 ∂μ)≤ε/16:=by simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hErr
  let M:=μ.real univ
  have hM:0≤M:=ENNReal.toReal_nonneg
  let δ:=Real.sqrt (ε/(16*(M+1)))
  have hδ:0<δ:=Real.sqrt_pos.2 (by positivity)
  obtain ⟨p,hp⟩:=plate_polynomial_uniform_ball g hg hδ
  let P(x:Fin d→ℝ):ℝ:=eval x p
  have hP:MemLp P 2 μ:=plate_polynomial_ball_memLp p
  have HB:∀ᵐx ∂μ,(g x-P x)^2≤δ^2:=by
    filter_upwards [ae_restrict_mem (actual_originBall_measurable d)] with x hx
    have E:=hp x hx
    rw [Real.norm_eq_abs] at E
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hδ.le,abs_sub_comm]
    exact le_of_lt E
  have HE: (∫x,(g x-P x)^2 ∂μ)≤ε/16:=by
    have H:=integral_mono_ae (hgL'.sub hP).integrable_sq (integrable_const (δ^2)) HB
    rw [integral_const,smul_eq_mul] at H
    have hD:δ^2=ε/(16*(M+1)):=Real.sq_sqrt (by positivity)
    change _≤M*δ^2 at H
    rw [hD] at H
    have H2:M*(ε/(16*(M+1)))≤ε/16:=by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (show (0:ℝ)<16*(M+1) by positivity)).2
      nlinarith only [hε,hM]
    exact H.trans H2
  have hlim:=plate_polynomial_cutoff_L2 p
  obtain ⟨n,hn⟩:=((tendsto_order.1 hlim).2 (ε/16) (by positivity)).exists
  let Q:=plateAngularProbe n p
  have hQ:MemLp Q 2 μ:=plate_probe_ball_memLp n p
  refine ⟨n,p,?_⟩
  let a:=F-g
  let b:=g-P
  let c:=P-Q
  have ha:MemLp a 2 μ:=hF.sub hgL'
  have hb:MemLp b 2 μ:=hgL'.sub hP
  have hc:MemLp c 2 μ:=hP.sub hQ
  have H:=plate_three_L2_sum μ ha hb hc
  have E:(fun x=>(a x+b x+c x)^2)=(fun x=>(F x-Q x)^2):=by
    funext x
    change ((F x-g x)+(g x-P x)+(P x-Q x))^2=_
    ring
  rw [E] at H
  change (∫x,(F x-Q x)^2 ∂μ)≤3*((∫x,(F x-g x)^2 ∂μ)+(∫x,(g x-P x)^2 ∂μ)+(∫x,(P x-Q x)^2 ∂μ)) at H
  change (∫x,(P x-Q x)^2 ∂μ)<ε/16 at hn
  change (∫x,(F x-Q x)^2 ∂μ)≤ε
  exact H.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hErr' HE) hn.le) (by norm_num:0≤(3:ℝ))).trans (by linarith only [hε]))

#print axioms plate_polynomial_uniform_ball
#print axioms plate_polynomial_cutoff_L2
#print axioms plate_angular_probes_dense
end
end ChasmanFreePlate
