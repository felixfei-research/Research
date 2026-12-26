import ChasmanBallAffineContraction

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 2500000

def plateGradientEnergy {d:ℕ} (F:(Fin d→ℝ)→ℝ) (x:Fin d→ℝ):ℝ:=
  ∑ j,(platePartial F j x)^2

lemma plateGradientEnergy_nonneg {d:ℕ} (F:(Fin d→ℝ)→ℝ) (x:Fin d→ℝ):
    0≤plateGradientEnergy F x:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
lemma plateGradientEnergy_continuous {d:ℕ} {F:(Fin d→ℝ)→ℝ} (hF:ContDiff ℝ 1 F):
    Continuous (plateGradientEnergy F):=by
  unfold plateGradientEnergy platePartial
  exact continuous_finset_sum _ (fun j _=>((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2)

def plateLineSlope {d:ℕ} (F:(Fin d→ℝ)→ℝ) (x y:Fin d→ℝ) (t:ℝ):ℝ:=
  fderiv ℝ F (plateSegment x y t) (y-x)

lemma plate_segment_eq_line {d:ℕ} (x y:Fin d→ℝ) (t:ℝ):
    plateSegment x y t=x+t•(y-x):=by
  funext i
  simp [plateSegment]
  ring

lemma plate_segment_continuous {d:ℕ} (x y:Fin d→ℝ):
    Continuous (plateSegment x y):=by
  rw [show plateSegment x y = (fun t:ℝ=>x+t•(y-x)) from funext (plate_segment_eq_line x y)]
  fun_prop

lemma plate_lineSlope_continuous {d:ℕ} {F:(Fin d→ℝ)→ℝ} (hF:ContDiff ℝ 1 F)
    (x y:Fin d→ℝ):
    Continuous (plateLineSlope F x y):=by
  unfold plateLineSlope
  exact ((hF.continuous_fderiv (by norm_num)).comp (plate_segment_continuous x y)).clm_apply continuous_const

lemma plate_segment_derivative {d:ℕ} {F:(Fin d→ℝ)→ℝ} (hF:ContDiff ℝ 1 F)
    (x y:Fin d→ℝ) (t:ℝ):
    HasDerivAt (fun u=>F (plateSegment x y u)) (plateLineSlope F x y t) t:=by
  have D:HasDerivAt (plateSegment x y) (y-x) t:=by
    rw [show plateSegment x y = (fun t:ℝ=>x+t•(y-x)) from funext (plate_segment_eq_line x y)]
    convert ((hasDerivAt_id t).smul_const (y-x)).const_add x using 1
    simp
  exact ((hF.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t D

lemma plate_fderiv_coord_sum {d:ℕ} (F:(Fin d→ℝ)→ℝ) (x v:Fin d→ℝ):
    fderiv ℝ F x v=∑ j,v j*platePartial F j x:=by
  have E:v=∑ j:Fin d,(v j)•(fun i=>actualDelta i j):=by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp [actualDelta,mul_ite]
  conv_lhs=>rw [E]
  rw [map_sum]
  simp [platePartial,smul_eq_mul]

lemma plate_half_segment_slope_sq {d:ℕ} {F:(Fin d→ℝ)→ℝ}
    {R:ℝ} (hR:0<R) (hR1:R≤1) {x y:Fin d→ℝ}
    (hx:x∈actualRadiusBall d R) (hy:y∈actualRadiusBall d R) (t:ℝ):
    (plateLineSlope F x y t)^2≤4*plateGradientEnergy F (plateSegment x y t):=by
  have hx':actualRadius x<R:=hx
  have hy':actualRadius y<R:=hy
  have Hrad:actualRadius (y-x)≤2:=by
    have H:actualRadius (y-x)≤actualRadius y+actualRadius x:=by
      simpa [sub_eq_add_neg,actual_radius_neg] using actual_radius_triangle y (-x)
    linarith only [H,hx',hy',hR1]
  have Hsum:(∑ i:Fin d,(y i-x i)^2)≤4:=by
    change (∑ i:Fin d,((y-x) i)^2)≤4
    rw [← actual_radius_sq (y-x)]
    nlinarith only [Hrad,actual_radius_nonneg (y-x)]
  unfold plateLineSlope
  rw [plate_fderiv_coord_sum]
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin d))
    (fun j=>(y-x) j) (fun j=>platePartial F j (plateSegment x y t))
  exact H.trans (mul_le_mul_of_nonneg_right Hsum (plateGradientEnergy_nonneg F _))

/-- Jensen on an interval of length one half, obtained by integrating
the square of g minus twice its integral. -/
private lemma half_interval_square (g:ℝ→ℝ) (hg:Continuous g):
    (∫ t in Ioc (0:ℝ) (1/2),g t)^2≤
      (1/2)*(∫ t in Ioc (0:ℝ) (1/2),(g t)^2):=by
  let μ:Measure ℝ := volume.restrict (Ioc 0 (1/2))
  let m:=∫ t,g t ∂μ
  have hi:Integrable g μ:=(hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsq:Integrable (fun t=>(g t)^2) μ:=((hg.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hc:Integrable (fun _:ℝ=>4*m^2) μ:=integrable_const _
  have H:0≤∫ t,(g t-2*m)^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have E:(fun t:ℝ=>(g t-2*m)^2)=fun t=>(g t)^2-(4*m)*g t+4*m^2:=by funext t;ring
  rw [E] at H
  change 0≤∫ t,((fun t=>g t^2)-(fun t=>4*m*g t)) t+(fun _:ℝ=>4*m^2) t ∂μ at H
  rw [integral_add (hsq.sub (hi.const_mul _)) hc] at H
  simp only [Pi.sub_apply] at H
  rw [integral_sub hsq (hi.const_mul _),integral_const_mul,integral_const] at H
  have hvol:μ.real univ=1/2:=by
    dsimp [μ]; rw [measureReal_restrict_apply_univ,Measure.real_def,Real.volume_Ioc]
    norm_num
  rw [hvol,smul_eq_mul] at H
  change m^2≤(1/2)*(∫ t,(g t)^2 ∂μ)
  nlinarith only [H]

/-- A single half segment costs at most twice the actual squared
gradient integral along it; no pointwise Euclidean Lipschitz estimate
or global support assumption. -/
theorem smooth_half_segment_bound {d:ℕ} {F:(Fin d→ℝ)→ℝ} (hF:ContDiff ℝ 1 F)
    {R:ℝ} (hR:0<R) (hR1:R≤1) {x y:Fin d→ℝ}
    (hx:x∈actualRadiusBall d R) (hy:y∈actualRadiusBall d R):
    (F (plateSegment x y (1/2))-F x)^2≤
      2*(∫ t in Ioc (0:ℝ) (1/2),plateGradientEnergy F (plateSegment x y t)):=by
  let g:=plateLineSlope F x y
  have hg:Continuous g:=plate_lineSlope_continuous hF x y
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>plate_segment_derivative hF x y t) (hg.intervalIntegrable (0:ℝ) (1/2))
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)] at H
  have h0:plateSegment x y 0=x:=by simp [plateSegment]
  rw [h0] at H
  have hJ:=half_interval_square g hg
  rw [H] at hJ
  have hC:Continuous (fun t=>plateGradientEnergy F (plateSegment x y t)):=
    (plateGradientEnergy_continuous hF).comp (plate_segment_continuous x y)
  have hsq:IntegrableOn (fun t=>g t^2) (Ioc (0:ℝ) (1/2)) volume:=
    ((hg.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hE:IntegrableOn (fun t=>4*plateGradientEnergy F (plateSegment x y t)) (Ioc (0:ℝ) (1/2)) volume:=
    (((continuous_const.mul hC).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have Hm:=integral_mono hsq hE (fun t=>plate_half_segment_slope_sq hR hR1 hx hy t)
  rw [integral_const_mul] at Hm
  linarith only [hJ,Hm]

/-- Symmetrized two half segments use positive Jacobian ≥2^-d in the
subsequent L² convex-domain estimate. -/
theorem smooth_pair_segment_bound {d:ℕ} {F:(Fin d→ℝ)→ℝ} (hF:ContDiff ℝ 1 F)
    {R:ℝ} (hR:0<R) (hR1:R≤1) {x y:Fin d→ℝ}
    (hx:x∈actualRadiusBall d R) (hy:y∈actualRadiusBall d R):
    (F x-F y)^2≤
      4*(∫ t in Ioc (0:ℝ) (1/2),plateGradientEnergy F (plateSegment x y t))+
      4*(∫ t in Ioc (0:ℝ) (1/2),plateGradientEnergy F (plateSegment y x t)):=by
  have hmid:plateSegment y x (1/2)=plateSegment x y (1/2):=by
    funext j
    simp [plateSegment]
    ring
  have H:=smooth_half_segment_bound hF hR hR1 hx hy
  have H':=smooth_half_segment_bound hF hR hR1 hy hx
  rw [hmid] at H'
  nlinarith only [H,H',sq_nonneg (F x+F y-2*F (plateSegment x y (1/2)))]

#print axioms smooth_pair_segment_bound
end
end ChasmanFreePlate
