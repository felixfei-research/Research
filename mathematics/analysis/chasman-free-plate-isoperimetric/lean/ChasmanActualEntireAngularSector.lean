import ChasmanActualFirstRegularBallMode

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_haar_linear_ae {d:ℕ}(w:PlateOG d→ℝ)(hw:Measurable w)
    {C:ℝ}(hC:0≤C)(hb:∀R,|w R|≤C)
    {f g:(Fin d→ℝ)→ℝ}(hf:Measurable f)(hg:Measurable g)
    (hF:MemLp f 2 (volume.restrict (actualOriginBall d)))
    (hG:MemLp g 2 (volume.restrict (actualOriginBall d)))(a b:ℝ):
    plateHaarAvgF w (fun x=>a*f x+b*g x)=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>a*plateHaarAvgF w f x+b*plateHaarAvgF w g x):=by
  let μ:=volume.restrict (actualOriginBall d)
  let ν:=plateOGHaar d
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have If:∀ᵐx∂μ,Integrable (fun R=>plateHaarRotF w f R x) ν:=
    ((plate_weighted_function_memLp w hw hC hb hf hF).integrable (by norm_num)).prod_left_ae
  have Ig:∀ᵐx∂μ,Integrable (fun R=>plateHaarRotF w g R x) ν:=
    ((plate_weighted_function_memLp w hw hC hb hg hG).integrable (by norm_num)).prod_left_ae
  filter_upwards [If,Ig] with x hx hy
  change (∫R,plateHaarRotF w (fun y=>a*f y+b*g y) R x ∂ν)=_
  have E:(fun R=>plateHaarRotF w (fun y=>a*f y+b*g y) R x)=
    (fun R=>a*plateHaarRotF w f R x+b*plateHaarRotF w g R x):=by
    funext R
    unfold plateHaarRotF plateRotFun
    ring
  rw [E,integral_add (hx.const_mul a) (hy.const_mul b),integral_const_mul,integral_const_mul]
  rfl

lemma plate_haar_avgG_meas_actual {d:ℕ}{w:PlateOG d→ℝ}(hw:Measurable w)
    {G:Fin d→(Fin d→ℝ)→ℝ}(hG:∀j,Measurable (G j))(j:Fin d):
    Measurable (plateHaarAvgG w G j):=by
  unfold plateHaarAvgG plateProbabilityAverage
  exact (plateHaarRotG_meas hw hG j).stronglyMeasurable.integral_prod_left.measurable

lemma plate_haar_avgH_meas_actual {d:ℕ}{w:PlateOG d→ℝ}(hw:Measurable w)
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hH:∀j k,Measurable (H j k))(j k:Fin d):
    Measurable (plateHaarAvgH w H j k):=by
  unfold plateHaarAvgH plateProbabilityAverage
  exact (plateHaarRotH_meas hw hH j k).stronglyMeasurable.integral_prod_left.measurable

/-- The whole actual first minimizing eigenspace is in the degree-one
Haar sector: a nonzero residual (I-P1)T would be another minimizing
weak graph, annihilated by P1, contradicting the proved strict higher
angular energy gap. No assumption that the original minimizer is
degree one is used. -/
theorem plate_actual_entire_first_trace_projection {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k)):
    T.F=ᵐ[volume.restrict (actualOriginBall d)] plateHaarAvgF (plateTraceWeight d) T.F:=by
  let μ:=volume.restrict (actualOriginBall d)
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  let w:=plateTraceWeight d
  have hw:Measurable w:=plateTraceWeight_meas d
  have hb:∀R,|w R|≤(d:ℝ)^2:=plateTraceWeight_bound d
  let F:=plateHaarAvgF w T.F
  let G:=plateHaarAvgG w T.G
  let H:=plateHaarAvgH w T.H
  have hW:PlateWeakH2 (actualOriginBall d) F G H:=
    plate_haar_average_weakH2 w hw (sq_nonneg _) hb T.weak hF hG hH
  have hM:(∫x,F x∂μ)=0:=plate_haar_average_mean_zero w hw (sq_nonneg _) hb T.weak hF hG hH T.mean
  have hE:PlateBallWeakFirstEigen σ τ F G H:=
    plate_haar_average_first_eigen hτ.le hσ hσ' T hMin w hw (sq_nonneg _) hb hF hG hH
  have hTE:=plate_normalized_first_weak_eigen hτ.le hσ hσ' T hMin
  have hPF:Measurable F:=plate_haar_avgF_meas hw hF
  have hPG:∀j,Measurable (G j):=plate_haar_avgG_meas_actual hw hG
  have hPH:∀j k,Measurable (H j k):=plate_haar_avgH_meas_actual hw hH
  let a:ℝ:=-1
  let Rf(x:Fin d→ℝ):ℝ:=T.F x+a*F x
  let Rg(j:Fin d)(x:Fin d→ℝ):ℝ:=T.G j x+a*G j x
  let Rh(j k:Fin d)(x:Fin d→ℝ):ℝ:=T.H j k x+a*H j k x
  have HR:PlateWeakH2 (actualOriginBall d) Rf Rg Rh:=
    plate_ball_weakH2_add T.weak (plate_weakH2_const_mul a hW)
  have HRM:(∫x,Rf x∂μ)=0:=plate_ball_variation_mean T.weak.1 hW.1 T.mean hM a
  have HRenergy:(∫x,plateWeakEnergy σ τ Rg Rh x∂μ)=ω*(∫x,Rf x^2∂μ):=by
    have B:=plate_ball_bilinear_affine_self (σ:=σ) (τ:=τ) T.weak hW a
    rw [plate_ball_bilinear_self HR,plate_ball_bilinear_self T.weak,plate_ball_bilinear_self hW] at B
    have C:=hTE F G H hW hM
    have D:=plate_weak_first_eigen_energy hW hM hE
    have E:=plate_ball_mass_affine T.weak.1 hW.1 a
    change (∫x,plateWeakEnergy σ τ Rg Rh x∂μ)=_ at B
    change (∫x,Rf x^2∂μ)=_ at E
    rw [B,E,C,D]
    change (∫x,plateWeakEnergy σ τ T.G T.H x∂μ)=ω at hMin
    rw [hMin,T.mass]
    ring
  have HRp:plateHaarAvgF w Rf=ᵐ[μ] (fun _=>0):=by
    have P:=plate_haar_linear_ae w hw (sq_nonneg _) hb hF hPF T.weak.1 hW.1 1 a
    simp only [one_mul] at P
    have Idem:=plate_actual_trace_first_idempotent hd hτ hσ hσ' T hMin hF hG hH
    filter_upwards [P,Idem] with x hx hi
    change plateHaarAvgF w Rf x=0
    rw [show plateHaarAvgF w Rf x=F x+a*plateHaarAvgF w F x from hx]
    rw [show plateHaarAvgF w F x=F x from hi]
    unfold a
    ring
  let m:=∫x,Rf x^2∂μ
  have hm0:0≤m:=integral_nonneg (fun _=>sq_nonneg _)
  have hm:m=0:=by
    by_contra h
    have hmP:0<m:=lt_of_le_of_ne hm0 (Ne.symm h)
    let c:ℝ:=(Real.sqrt m)⁻¹
    have hc:c^2*m=1:=by unfold c;rw [inv_pow,Real.sq_sqrt hm0,inv_mul_cancel₀ h]
    have hNorm:(∫x,(c*Rf x)^2∂μ)=1:=by simp only [mul_pow,integral_const_mul];exact hc
    let S:PlateBallNormalizedTrial d:=⟨fun x=>c*Rf x,fun j x=>c*Rg j x,fun j k x=>c*Rh j k x,
      plate_weakH2_const_mul c HR,by rw [integral_const_mul,HRM,mul_zero],hNorm⟩
    have hSE:S.energy σ τ=ω:=by
      unfold PlateBallNormalizedTrial.energy S
      rw [plate_weakEnergy_scale,integral_const_mul,HRenergy]
      change c^2*(ω*m)=ω
      rw [←mul_left_comm ω]
      rw [hc,mul_one]
    have hRf:Measurable Rf:=hF.add (measurable_const.mul hPF)
    have hRg:∀j,Measurable (Rg j):=fun j=>(hG j).add (measurable_const.mul (hPG j))
    have hRh:∀j k,Measurable (Rh j k):=fun j k=>(hH j k).add (measurable_const.mul (hPH j k))
    have hS0:plateHaarAvgF w S.F=ᵐ[μ] (fun _=>0):=by
      have E:=plate_haar_linear_ae w hw (sq_nonneg _) hb hRf hRf HR.1 HR.1 c 0
      simp only [zero_mul,add_zero] at E
      filter_upwards [E,HRp] with x hx hy
      change plateHaarAvgF w S.F x=0
      change plateHaarAvgF w S.F x=c*plateHaarAvgF w Rf x at hx
      rw [hx,show plateHaarAvgF w Rf x=0 from hy,mul_zero]
    have hMass0:(∫x in actualOriginBall d,(plateHaarAvgF w S.F x)^2)=0:=by
      have E:(fun x=>(plateHaarAvgF w S.F x)^2)=ᵐ[μ] (fun _=>0):=
        hS0.mono (fun x hx=>by change (plateHaarAvgF w S.F x)^2=0;rw [show plateHaarAvgF w S.F x=0 from hx];norm_num)
      rw [integral_congr_ae E,integral_zero]
    exact (plate_actual_first_degree_one_nonzero hd hτ hσ hσ' S hSE
      (measurable_const.mul hRf) (fun j=>measurable_const.mul (hRg j))
      (fun j k=>measurable_const.mul (hRh j k))).ne' hMass0
  have Hzero:Rf=ᵐ[μ] (fun _=>0):=plate_ball_mass_zero_ae HR.1 hm
  filter_upwards [Hzero] with x hx
  change T.F x+a*F x=0 at hx
  unfold a at hx
  linarith

#print axioms plate_haar_linear_ae
#print axioms plate_actual_entire_first_trace_projection
end
end ChasmanFreePlate
