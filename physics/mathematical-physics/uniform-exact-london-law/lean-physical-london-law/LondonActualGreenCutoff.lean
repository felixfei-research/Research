import LondonActualSignedFieldL2

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonGreenCut (χ:E→ℝ)(t:ℝ)(x:E):ℝ:=χ (t⁻¹ • x)
def londonGreenCutGrad (g:E→E)(t:ℝ)(x:E):E:=t⁻¹ • g (t⁻¹ • x)

theorem actual_london_green_cut_derivative (χ:E→ℝ)(g:E→E)
    (hD:∀x,HasFDerivAt χ (innerSL ℝ (g x)) x)(t:ℝ)(x:E):
    HasFDerivAt (londonGreenCut χ t) (innerSL ℝ (londonGreenCutGrad g t x)) x:=by
  have hh:HasFDerivAt (fun v:E=>t⁻¹ • v) (t⁻¹ • ContinuousLinearMap.id ℝ E) x:=
    (hasFDerivAt_id x).const_smul _
  convert (hD (t⁻¹ • x)).comp x hh using 1
  ext v
  simp [londonGreenCutGrad]

theorem actual_london_green_cut_geometry (χ:E→ℝ)(g:E→E)
    (h0:∀x,0≤χ x)(h1:∀x,χ x≤1)(hInner:∀x,‖x‖≤1→χ x=1)
    (hOuter:∀x,2≤‖x‖→χ x=0)
    (hgIn:∀x,‖x‖≤1→g x=0)(hgOut:∀x,2≤‖x‖→g x=0)
    {C:ℝ}(_hC:0≤C)(hg:∀x,‖g x‖≤C){t:ℝ}(ht:0<t)(x:E):
    0≤londonGreenCut χ t x ∧ londonGreenCut χ t x≤1 ∧
    (‖x‖≤t→londonGreenCut χ t x=1 ∧ londonGreenCutGrad g t x=0) ∧
    (2*t≤‖x‖→londonGreenCut χ t x=0 ∧ londonGreenCutGrad g t x=0) ∧
    ‖londonGreenCutGrad g t x‖≤C/t:=by
  have hn:‖t⁻¹ • x‖=‖x‖/t:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    ring
  refine ⟨h0 _,h1 _,?_,?_,?_⟩
  · intro h
    have hS:‖t⁻¹ • x‖≤1:=by rw [hn]; exact (div_le_iff₀ ht).2 (by simpa using h)
    simp [londonGreenCut,londonGreenCutGrad,hInner _ hS,hgIn _ hS]
  · intro h
    have hS:2≤‖t⁻¹ • x‖:=by rw [hn]; exact (le_div_iff₀ ht).2 h
    simp [londonGreenCut,londonGreenCutGrad,hOuter _ hS,hgOut _ hS]
  · unfold londonGreenCutGrad
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),div_eq_mul_inv,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hg _) (inv_nonneg.mpr ht.le)

/-- Actual compact C¹ product test used in the weak Newton equation. -/
theorem actual_london_green_cut_product
    (χ Φ:E→ℝ)(g F:E→E)
    (hχ:Continuous χ)(hΦ:Continuous Φ)(hg:Continuous g)(hF:Continuous F)
    (hDχ:∀x,HasFDerivAt χ (innerSL ℝ (g x)) x)
    (hDΦ:∀x,HasFDerivAt Φ (innerSL ℝ (F x)) x)
    (hOuter:∀x,2≤‖x‖→χ x=0)
    {t:ℝ}(ht:0<t):
    let U:=fun x=>londonGreenCut χ t x * Φ x
    let V:=fun x=>londonGreenCut χ t x • F x + Φ x • londonGreenCutGrad g t x
    Continuous U ∧ Continuous V ∧ (∀x,HasFDerivAt U (innerSL ℝ (V x)) x) ∧
      (∀x,2*t≤‖x‖→U x=0):=by
  dsimp only
  unfold londonGreenCut londonGreenCutGrad
  refine ⟨by fun_prop,by fun_prop,?_,?_⟩
  · intro x
    have H:=(actual_london_green_cut_derivative χ g hDχ t x).mul (hDΦ x)
    change HasFDerivAt (fun x=>χ (t⁻¹ • x)*Φ x) _ x
    convert H using 1
    ext v
    simp [londonGreenCut,londonGreenCutGrad]
  · intro x hx
    have H:2≤‖t⁻¹ • x‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
      have HH:2≤‖x‖/t:=(le_div_iff₀ ht).2 hx
      convert HH using 1
      ring
    simp [hOuter _ H]

#print axioms actual_london_green_cut_derivative
#print axioms actual_london_green_cut_geometry
#print axioms actual_london_green_cut_product
end
end LondonLower
