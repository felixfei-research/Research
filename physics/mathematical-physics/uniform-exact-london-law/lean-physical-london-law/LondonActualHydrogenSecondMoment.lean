import LondonActualCorrelatedMarginalMain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonHydrogenMomentPrimitive (r:ℝ):ℝ:=-(r^4/2+r^3+3*r^2/2+3*r/2+3/4)*Real.exp (-2*r)

lemma actual_london_hydrogen_moment_derivative (r:ℝ):
    HasDerivAt londonHydrogenMomentPrimitive (r^4*Real.exp (-2*r)) r:=by
  have h4:=((hasDerivAt_id r).pow 4).div_const 2
  have h3:=(hasDerivAt_id r).pow 3
  have h2:=(((hasDerivAt_id r).pow 2).const_mul 3).div_const 2
  have h1:=((hasDerivAt_id r).const_mul 3).div_const 2
  have hP:HasDerivAt (fun x:ℝ=>-(x^4/2+x^3+3*x^2/2+3*x/2+3/4)) (-(2*r^3+3*r^2+3*r+3/2)) r:=by
    convert ((((h4.add h3).add h2).add h1).add_const (3/4)).neg using 1 <;> simp <;> ring
  have hExp:HasDerivAt (fun x:ℝ=>Real.exp (-2*x)) (-2*Real.exp (-2*r)) r:=by
    convert (Real.hasDerivAt_exp (-2*r)).comp r ((hasDerivAt_id r).const_mul (-2)) using 1 <;> simp <;> ring
  convert hP.mul hExp using 1
  ring

lemma actual_london_hydrogen_moment_limit:Tendsto londonHydrogenMomentPrimitive atTop (𝓝 0):=by
  have hAt:Tendsto (fun r:ℝ=>2*r) atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num:0<(2:ℝ))).2 tendsto_id
  have H4: Tendsto (fun r:ℝ=>(2*r)^4*Real.exp (-(2*r))) atTop (𝓝 0):=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hAt
  have H3: Tendsto (fun r:ℝ=>(2*r)^3*Real.exp (-(2*r))) atTop (𝓝 0):=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hAt
  have H2: Tendsto (fun r:ℝ=>(2*r)^2*Real.exp (-(2*r))) atTop (𝓝 0):=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hAt
  have H1: Tendsto (fun r:ℝ=>(2*r)*Real.exp (-(2*r))) atTop (𝓝 0):=by simpa only [Function.comp_def,pow_one] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hAt
  have H0: Tendsto (fun r:ℝ=>Real.exp (-(2*r))) atTop (𝓝 0):=by simpa only [Function.comp_def,pow_zero,one_mul] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hAt
  have H:=(((((H4.const_mul (1/32)).add (H3.const_mul (1/8))).add (H2.const_mul (3/8))).add (H1.const_mul (3/4))).add (H0.const_mul (3/4))).neg
  convert H using 1
  · funext r
    unfold londonHydrogenMomentPrimitive
    rw [show (-2:ℝ)*r=-(2*r) by ring]; ring
  · norm_num

theorem actual_london_hydrogen_radial_second_moment:
    IntegrableOn (fun r:ℝ=>r^4*Real.exp (-2*r)) (Ioi 0) ∧
      (∫r in Ioi (0:ℝ),r^4*Real.exp (-2*r))=3/4:=by
  have hD:∀r∈Ici (0:ℝ),HasDerivAt londonHydrogenMomentPrimitive (r^4*Real.exp (-2*r)) r:=fun r _=>actual_london_hydrogen_moment_derivative r
  have hP:∀r∈Ioi (0:ℝ),0≤r^4*Real.exp (-2*r):=by intro r _; positivity
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hD hP actual_london_hydrogen_moment_limit,
    by rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD hP actual_london_hydrogen_moment_limit]; norm_num [londonHydrogenMomentPrimitive]⟩

include μ in
/-- Actual hydrogen normalized second moment is exactly three in
physical atomic coordinates, not a uniform-moment premise. -/
theorem actual_london_hydrogen_physical_second_moment (hDim:Module.finrank ℝ E=3):
    Integrable (fun x:E=>‖x‖^2*(londonHydrogenOrbital μ x)^2) μ ∧
      (∫x:E,‖x‖^2*(londonHydrogenOrbital μ x)^2 ∂μ)=3:=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let f:=fun r:ℝ=>r^2*Real.exp (-2*r)
  have hM:=actual_london_hydrogen_mass_pos μ hDim
  have hEq:(fun x:E=>‖x‖^2*(londonHydrogenOrbital μ x)^2)=
       fun x=>f ‖x‖*(londonHydrogenMass μ)⁻¹:=by
    funext x
    unfold londonHydrogenOrbital londonHydrogenRaw f
    rw [div_pow,Real.sq_sqrt hM.le,pow_two (Real.exp _),←Real.exp_add,div_eq_mul_inv]
    rw [show -‖x‖+-‖x‖=(-2:ℝ)*‖x‖ by ring]
    ring
  have hInt: Integrable (fun x:E=>f ‖x‖) μ:=by
    rw [integrable_fun_norm_addHaar μ (f:=f),hDim]
    simp only [Nat.reduceSub,nsmul_eq_mul,smul_eq_mul]
    have H:(fun r:ℝ=>r^2*f r)=fun r=>r^4*Real.exp (-2*r):=by funext r; unfold f; ring
    rw [H]; exact actual_london_hydrogen_radial_second_moment.1
  refine ⟨?_,?_⟩
  · rw [hEq]; exact hInt.mul_const _
  · rw [hEq,integral_mul_const,integral_fun_norm_addHaar μ f,hDim]
    simp only [Nat.reduceSub,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
    have H:(fun r:ℝ=>r^2*f r)=fun r=>r^4*Real.exp (-2*r):=by funext r; unfold f; ring
    rw [H,actual_london_hydrogen_radial_second_moment.2]
    have hV:μ.real (ball (0:E) 1)≠0:=by intro he; unfold londonHydrogenMass at hM; rw [he] at hM; norm_num at hM
    unfold londonHydrogenMass
    field_simp [hV]
    <;> ring

include μ in
/-- Normalized cutoff physical orbitals have a uniform second moment
at sufficiently large radius; proved from their actual hydrogen
second moment and exact cutoff mass deficit. -/
theorem actual_london_cutoff_physical_second_moment (hDim:Module.finrank ℝ E=3)
    (χ:ℝ→ℝ)(hχ:Continuous χ)(hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0):
    ∃R:ℝ,0<R∧∀s:ℝ,R≤s→
      Integrable (fun x:E=>‖x‖^2*(londonGroundCutOrbital μ χ s x)^2) μ ∧
       (∫x:E,‖x‖^2*(londonGroundCutOrbital μ χ s x)^2 ∂μ)≤6:=by
  have H:=actual_london_hydrogen_cutoff_tail_decay.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  obtain ⟨L,hL⟩:=eventually_atTop.1 H
  let R:=max 1 L
  have hR:0<R:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro s hs
  have hsp:0<s:=hR.trans_le hs
  have hs1:1≤s:=(le_max_left (1:ℝ) L).trans hs
  have hCut:=actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hsp
  let β:=londonGroundCutMass μ χ s
  let f:=londonGroundCutRaw μ χ s
  let g:=londonHydrogenOrbital μ
  have hTail:londonGroundTail s≤1/2:=by
    have H:=hL s ((le_max_right _ _).trans hs)
    change s^6*londonGroundTail s<1/2 at H
    have h1:1≤s^6:=one_le_pow₀ hs1
    have hT:0≤londonGroundTail s:=by unfold londonGroundTail; positivity
    have h2:=mul_le_mul_of_nonneg_right h1 hT
    linarith
  have hβ:1/2≤β:=by linarith only [hCut.1.2.2,hTail]
  have hG:=actual_london_hydrogen_physical_second_moment μ hDim
  have hPoint:∀x:E,‖x‖^2*(londonGroundCutOrbital μ χ s x)^2≤2*(‖x‖^2*(g x)^2):=by
    intro x
    change ‖x‖^2*((g x*χ (‖x‖/s))/Real.sqrt β)^2≤_
    have hPos:0<β:=hCut.1.1
    rw [div_pow,Real.sq_sqrt hPos.le,mul_pow]
    have h1:(χ (‖x‖/s))^2≤1:=by nlinarith only [hχ0 (‖x‖/s),hχ1 (‖x‖/s),mul_nonneg (hχ0 (‖x‖/s)) (sub_nonneg.mpr (hχ1 (‖x‖/s)))]
    have H:(g x)^2*(χ (‖x‖/s))^2/β≤2*(g x)^2:=by
      rw [div_le_iff₀ hPos]
      have H1:=mul_le_mul_of_nonneg_left h1 (sq_nonneg (g x))
      have H2:=mul_le_mul_of_nonneg_right hβ (sq_nonneg (g x))
      nlinarith only [H1,H2]
    have HH:=mul_le_mul_of_nonneg_left H (sq_nonneg ‖x‖)
    linarith
  have hI:Integrable (fun x:E=>‖x‖^2*(londonGroundCutOrbital μ χ s x)^2) μ:=by
    apply (hG.1.const_mul 2).mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul hCut.2.1.1.1)
    apply Eventually.of_forall
    intro x
    change ‖‖x‖^2*(londonGroundCutOrbital μ χ s x)^2‖≤_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hPoint x
  refine ⟨hI,?_⟩
  have H:=integral_mono hI (hG.1.const_mul 2) hPoint
  rw [integral_const_mul,hG.2] at H
  norm_num at H
  exact H

#print axioms actual_london_hydrogen_physical_second_moment
#print axioms actual_london_cutoff_physical_second_moment
end
end LondonLower
