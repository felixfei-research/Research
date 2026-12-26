import LondonActualC6UnconditionalSource
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ:Measure E) [IsAddHaarMeasure μ]

def londonWeakDirectional (v:E)(F D:E→ℝ):Prop:=
  ∀φ:E→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
    (∫x:E,D x*φ x ∂μ)=-(∫x:E,F x*deriv (fun t:ℝ=>φ (x+t•v)) 0 ∂μ)

lemma london_derivative_sequence {u:ℝ→ℝ}{d:ℝ}(h:HasDerivAt u d 0):
    Tendsto (fun n:ℕ=>(u (((n:ℝ)+1)⁻¹)-u 0)/(((n:ℝ)+1)⁻¹)) atTop (𝓝 d):=by
  let a:=fun n:ℕ=>((n:ℝ)+1)⁻¹
  have ha:∀n,0<a n:=fun n=>inv_pos.mpr (by positivity)
  have hAt:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hA:Tendsto a atTop (𝓝[≠] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨hAt,Eventually.of_forall (fun n=>by simpa using (ha n).ne')⟩
  have H:=(hasDerivAt_iff_tendsto_slope.mp h).comp hA
  simpa [Function.comp_def,slope_def_field,a] using H

/-- True weak integration-by-parts identity under a uniform
directional increment bound, with only a.e. line differentiation.
Uses the translation invariant full-space integral and both
dominated difference quotient limits; applies in the presence
of the actual Coulomb cusp. -/
theorem actual_london_weak_directional_ibp
    (v:E)(F G Df Dg:E→ℝ)(hF:Continuous F)(hG:Continuous G)
    (hFI:Integrable F μ)(hGI:Integrable G μ)(hGB:∃C,∀x:E,‖G x‖≤C)
    {K L:ℝ}(hK:0≤K)(hL:0≤L)
    (hFL:∀x:E,∀t:ℝ,‖F (x+t•v)-F x‖≤K*|t|)
    (hGL:∀x:E,∀t:ℝ,‖G (x+t•v)-G x‖≤L*|t|)
    (hFD:∀ᵐx ∂μ,HasDerivAt (fun t:ℝ=>F (x+t•v)) (Df x) 0)
    (hGD:∀ᵐx ∂μ,HasDerivAt (fun t:ℝ=>G (x+t•v)) (Dg x) 0):
    (∫x:E,Df x*G x ∂μ)=-(∫x:E,F x*Dg x ∂μ):=by
  let a:=fun n:ℕ=>((n:ℝ)+1)⁻¹
  have ha:∀n,0<a n:=fun n=>inv_pos.mpr (by positivity)
  let P:=fun n:ℕ=>fun x:E=>(F (x+a n•v)-F x)/a n*G x
  let Q:=fun n:ℕ=>fun x:E=>F x*((G (x+(-a n)•v)-G x)/a n)
  have hPmeas:∀n,AEStronglyMeasurable (P n) μ:=by intro n;unfold P;exact ((hF.comp (continuous_id.add continuous_const)).sub hF |>.div_const _ |>.mul hG).aestronglyMeasurable
  have hQmeas:∀n,AEStronglyMeasurable (Q n) μ:=by intro n;unfold Q;exact (hF.mul (((hG.comp (continuous_id.add continuous_const)).sub hG).div_const _)).aestronglyMeasurable
  have hPdom:∀n x,‖P n x‖≤K*‖G x‖:=by
    intro n x
    unfold P
    rw [norm_mul,norm_div,Real.norm_eq_abs (a n),abs_of_pos (ha n)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (ha n)).mpr (by simpa [abs_of_pos (ha n)] using hFL x (a n))) (norm_nonneg _)
  have hQdom:∀n x,‖Q n x‖≤L*‖F x‖:=by
    intro n x
    unfold Q
    rw [norm_mul,norm_div,Real.norm_eq_abs (a n),abs_of_pos (ha n),mul_comm L]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (ha n)).mpr (by simpa [abs_neg,abs_of_pos (ha n)] using hGL x (-a n))) (norm_nonneg _)
  have hPlim:∀ᵐx ∂μ,Tendsto (fun n=>P n x) atTop (𝓝 (Df x*G x)):=by
    filter_upwards [hFD] with x hx
    simpa [P,a] using (london_derivative_sequence hx).mul_const (G x)
  have hQlim:∀ᵐx ∂μ,Tendsto (fun n=>Q n x) atTop (𝓝 (-F x*Dg x)):=by
    filter_upwards [hGD] with x hx
    have hB:HasDerivAt (fun t:ℝ=>G (x+(-t)•v)) (-Dg x) 0:=by
      have hh:HasDerivAt (fun t:ℝ=>G (x+t•v)) (Dg x) ((fun t:ℝ=>-t) 0):=by simpa using hx
      have H:=hh.comp 0 (hasDerivAt_id (0:ℝ)).neg
      simpa [Function.comp_def] using H
    have H:=(london_derivative_sequence hB).const_mul (F x)
    simpa [Q,a,mul_neg,neg_mul] using H
  have hPi:=tendsto_integral_of_dominated_convergence (fun x=>K*‖G x‖) hPmeas (hGI.norm.const_mul K) (fun n=>Eventually.of_forall (hPdom n)) hPlim
  have hQi:=tendsto_integral_of_dominated_convergence (fun x=>L*‖F x‖) hQmeas (hFI.norm.const_mul L) (fun n=>Eventually.of_forall (hQdom n)) hQlim
  have hEq:∀n,(∫x:E,P n x ∂μ)=(∫x:E,Q n x ∂μ):=by
    intro n
    let w:=a n•v
    let U:=fun x:E=>F (x+w)*G x
    let V:=fun x:E=>F x*G (x-w)
    let C:=fun x:E=>F x*G x
    have hU:Integrable U μ:=by
      have ht:Integrable (F ∘ (fun x:E=>x+w)) μ:=(measurePreserving_add_right μ w).integrable_comp hF.aestronglyMeasurable |>.mpr hFI
      simpa [U,Function.comp_def,mul_comm] using ht.bdd_mul hG.aestronglyMeasurable hGB
    have hV:Integrable V μ:=by
      have hGc:Continuous (fun x:E=>G (x-w)):=hG.comp (continuous_id.sub continuous_const)
      simpa [V,mul_comm] using hFI.bdd_mul hGc.aestronglyMeasurable (by obtain ⟨C,hC⟩:=hGB;exact ⟨C,fun x=>hC (x-w)⟩)
    have hC:Integrable C μ:=by simpa [C,mul_comm] using hFI.bdd_mul hG.aestronglyMeasurable hGB
    have hUV:(∫x:E,U x ∂μ)=(∫x:E,V x ∂μ):=by
      convert integral_add_right_eq_self (μ:=μ) V w using 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp [U,V]
    have hPeq:P n=(fun x:E=>(U x-C x)/a n):=by
      funext x;unfold P U C w;ring
    have hQeq:Q n=(fun x:E=>(V x-C x)/a n):=by
      funext x;unfold Q V C w;rw [neg_smul,←sub_eq_add_neg];ring
    rw [hPeq,hQeq,integral_div,integral_div,integral_sub hU hC,integral_sub hV hC,hUV]
  have H:Tendsto (fun n:ℕ=>∫x:E,P n x ∂μ) atTop (𝓝 (∫x:E,-F x*Dg x ∂μ)):=by simpa only [hEq] using hQi
  have he:=tendsto_nhds_unique hPi H
  rw [he]
  simp_rw [neg_mul]
  exact integral_neg _
#print axioms actual_london_weak_directional_ibp
end
end LondonLower
