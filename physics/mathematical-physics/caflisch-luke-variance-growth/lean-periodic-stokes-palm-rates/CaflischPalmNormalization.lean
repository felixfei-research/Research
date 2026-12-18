import CaflischPhysicalPalm
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace CaflischStokes
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem packing_size_bias_dominance
    (palm uniform : Measure Ξ) (N : Ξ → ℝ) {probNonempty EN cap : ℝ}
    (hP : 0 ≤ probNonempty) (hEN : 0 < EN) (hcap : ∀ᵐ x ∂uniform, N x ≤ cap)
    (hLaw : palm = uniform.withDensity (fun x => ENNReal.ofReal (N x*probNonempty/EN))) :
    palm ≤ ENNReal.ofReal (cap*probNonempty/EN) • uniform := by
  rw [hLaw,← withDensity_const]
  apply withDensity_mono
  filter_upwards [hcap] with x hx
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx hP) hEN.le)

theorem palm_mean_from_stokes_energy
    (μ : Measure Ω) (palm : Measure Ξ) (V : Ξ→ℝ)
    (E θ : Ω → ℝ) {b κ κmin L C δ : ℝ} {d : ℕ}
    (hb : 0 < b) (hκ : 0 < κmin) (hκ' : κmin ≤ κ) (hL : 0 < L)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hE : Integrable E μ) (hE₀ : ∀ᵐ x ∂μ, 0 ≤ E x)
    (hθ : ∀ᵐ x ∂μ, δ ≤ θ x)
    (hr : AEStronglyMeasurable (fun x => E x/θ x) μ)
    (hAvg : (∫ x,E x ∂μ) ≤ C*L^d)
    (hEq : (∫ x,V x ∂palm) = (∫ x,E x/θ x ∂μ)/(b*κ*L^d)) :
    |∫ x,V x ∂palm| ≤ C/(δ*b*κmin) := by
  have hκ0 : 0 < κ := hκ.trans_le hκ'
  have hN : 0 < b*κ*L^d := by positivity
  have hEθ : ∀ᵐ x ∂μ, 0 ≤ E x/θ x ∧ E x/θ x ≤ E x/δ := by
    filter_upwards [hE₀,hθ] with x he ht
    exact ⟨div_nonneg he (hδ.le.trans ht), div_le_div_of_nonneg_left he hδ ht⟩
  have hir := (hE.div_const δ).mono' hr (hEθ.mono fun x h => by
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2)
  have hI := integral_mono_ae hir (hE.div_const δ) (hEθ.mono fun _ h => h.2)
  rw [integral_div] at hI
  rw [hEq,abs_of_nonneg (div_nonneg (integral_nonneg_of_ae (hEθ.mono fun _ h => h.1)) hN.le)]
  refine (div_le_div_of_nonneg_right (hI.trans (div_le_div_of_nonneg_right hAvg hδ.le))
    hN.le).trans ?_
  have he : C*L^d/δ/(b*κ*L^d) = C/(δ*b*κ) := by
    field_simp [hδ.ne',hb.ne',hκ0.ne',pow_ne_zero _ hL.ne']
  rw [he]
  exact div_le_div_of_nonneg_left hC (by positivity)
    (mul_le_mul_of_nonneg_left hκ' (by positivity))

end CaflischStokes
