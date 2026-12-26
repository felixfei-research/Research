import LondonActualHydrogenKineticBudget
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma london_cont_unit_support_properties (f:E→V)(hf:Continuous f)(hS:∀x:E,1≤‖x‖→f x=0):
    Integrable f μ ∧ ∃B:ℝ,0≤B ∧ ∀x,‖f x‖≤B:=by
  have hK:HasCompactSupport f:=HasCompactSupport.intro (K:=closedBall (0:E) 1) (isCompact_closedBall _ _) (by
    intro x hx
    apply hS
    exact le_of_lt (by simpa [mem_closedBall,dist_zero_right] using hx))
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨hf.integrable_of_hasCompactSupport hK,max B 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx:x∈closedBall (0:E) 1
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [hS x (le_of_lt (by simpa [mem_closedBall,dist_zero_right] using hx)),norm_zero]
    exact le_max_right _ _

/-- Unnormalized Newton exterior average of a nonnegative smooth
radial compact density, including a zero density. -/
theorem actual_london_unnormalized_smooth_radial_newton (hDim:Module.finrank ℝ E=3)
    (ζ:E→ℝ)(grad:E→E)(hζ:Continuous ζ)(hGrad:Continuous grad)
    (hDeriv:∀v,HasFDerivAt ζ (innerSL ℝ (grad v)) v)
    (hPos:∀v,0≤ζ v)
    (hSupp:∀v,1≤‖v‖→ζ v=0)(hGSupp:∀v,1≤‖v‖→grad v=0)
    (hRad:∀x y:E,‖x‖=‖y‖→ζ x=ζ y)
    (x:E)(hx:1≤‖x‖):
    londonUnitBlobPotential μ ζ x=(∫v:E,ζ v ∂μ)*‖x‖⁻¹:=by
  obtain ⟨hζI,B,hB,hBbound⟩:=london_cont_unit_support_properties μ ζ hζ hSupp
  obtain ⟨hGradI,C,hC,hCBound⟩:=london_cont_unit_support_properties μ grad hGrad hGSupp
  let m:=∫v:E,ζ v ∂μ
  by_cases hm:m=0
  · have hZ:∀v,ζ v=0:=by
      intro v
      by_contra! h
      have H:=integral_pos_of_integrable_nonneg_nonzero hζ hζI hPos h
      change 0<m at H
      linarith
    simp [londonUnitBlobPotential,hZ]
  · have hmpos:0<m:=lt_of_le_of_ne (integral_nonneg hPos) (Ne.symm hm)
    let f:=fun v:E=>m⁻¹*ζ v
    let g:=fun v:E=>m⁻¹ • grad v
    have hfc:Continuous f:=continuous_const.mul hζ
    have hgc:Continuous g:=hGrad.const_smul _
    have hfd:∀v,HasFDerivAt f (innerSL ℝ (g v)) v:=by
      intro v
      convert (hDeriv v).const_mul m⁻¹ using 1
      ext y
      simp [g,innerSL_apply,real_inner_smul_left]
    have hfs:∀v:E,1≤‖v‖→f v=0:=by intro v hv; simp [f,hSupp v hv]
    have hgs:∀v:E,1≤‖v‖→g v=0:=by intro v hv; simp [g,hGSupp v hv]
    obtain ⟨hfI,B',hB',hB'bound⟩:=london_cont_unit_support_properties μ f hfc hfs
    obtain ⟨hgI,C',hC',hC'bound⟩:=london_cont_unit_support_properties μ g hgc hgs
    have hFmass:(∫v:E,f v ∂μ)=1:=by
      unfold f
      rw [integral_const_mul]
      exact inv_mul_cancel₀ hm
    have hFpos:∀v:E,0≤f v:=fun v=>mul_nonneg (inv_nonneg.mpr hmpos.le) (hPos v)
    have hFrad:∀u v:E,‖u‖=‖v‖→f u=f v:=by intro u v H; simp [f,hRad u v H]
    have H:=(actual_london_radial_unit_newton μ hDim f g hfc hgc hfd hfI hgI hFmass hFpos hB' hC' hB'bound hC'bound hfs hgs hFrad).2 x hx
    have hEq:londonUnitBlobPotential μ f x=m⁻¹*londonUnitBlobPotential μ ζ x:=by
      unfold londonUnitBlobPotential f
      simp only [mul_assoc]
      rw [integral_const_mul]
    rw [hEq] at H
    calc
      _=m*(m⁻¹*londonUnitBlobPotential μ ζ x):=by rw [←mul_assoc,mul_inv_cancel₀ hm,one_mul]
      _=_:=by rw [H]

/-- Cusp regularization by the actual smooth norm sqrt(|x|²+a²).
The density and its genuine gradient both vanish outside the same
unit support, so there is no invented weak derivative hypothesis. -/
lemma london_radial_soft_profile (F F':ℝ→ℝ)(hF:Continuous F)(hF':Continuous F')
    (hD:∀t,HasDerivAt F (F' t) t)(hS:∀t≥(1:ℝ),F t=0)(hS':∀t≥(1:ℝ),F' t=0)
    (a:ℝ)(ha:0<a):
    let r:=fun x:E=>Real.sqrt (‖x‖^2+a^2)
    let ζ:=fun x:E=>F (r x)
    let grad:=fun x:E=>(F' (r x)/r x) • x
    Continuous ζ ∧ Continuous grad ∧ (∀x,HasFDerivAt ζ (innerSL ℝ (grad x)) x) ∧
    (∀x,1≤‖x‖→ζ x=0) ∧ (∀x,1≤‖x‖→grad x=0) ∧
    (∀x y:E,‖x‖=‖y‖→ζ x=ζ y):=by
  intro r ζ grad
  have hr:Continuous r:=by unfold r; fun_prop
  have hrpos:∀x:E,0<r x:=fun x=>Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos ha,sq_nonneg ‖x‖])
  have hrge:∀x:E,‖x‖≤r x:=by
    intro x
    apply (Real.le_sqrt (norm_nonneg x) (by positivity)).2
    change ‖x‖^2≤‖x‖^2+a^2
    linarith [sq_nonneg a]
  refine ⟨hF.comp hr,(hF'.comp hr |>.div hr (fun x=>(hrpos x).ne')).smul continuous_id,?_,?_,?_,?_⟩
  · intro x
    have hd:HasFDerivAt (fun y:E=>‖y‖^2+a^2) ((2:ℝ) • innerSL ℝ x) x:=by
      convert ((hasFDerivAt_id x).norm_sq).add_const (a^2) using 1 <;> simp [two_smul]
    have H:=hd.sqrt (by nlinarith [sq_pos_of_pos ha,sq_nonneg ‖x‖]:‖x‖^2+a^2≠0)
    have H2:HasFDerivAt r ((r x)⁻¹ • innerSL ℝ x) x:=by
      convert H using 1
      change (r x)⁻¹ • innerSL ℝ x=(1/(2*r x)) • (2:ℝ) • innerSL ℝ x
      rw [smul_smul]
      congr 1
      field_simp [(hrpos x).ne']
    convert (hD (r x)).comp_hasFDerivAt x H2 using 1
    ext y
    simp [grad,innerSL_apply,real_inner_smul_left,div_eq_mul_inv,mul_assoc]
  · intro x hx
    exact hS _ (hx.trans (hrge x))
  · intro x hx
    simp [grad,hS' _ (hx.trans (hrge x))]
  · intro x y hxy
    simp [ζ,r,hxy]

#print axioms actual_london_unnormalized_smooth_radial_newton
#print axioms london_radial_soft_profile
end
end LondonLower
