import ZwartKilledMoments
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set
open scoped ENNReal
namespace ZwartRough

theorem second_fourth_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → ℝ)
    (hz : Measurable z) (hzi : Integrable z μ) (hz2 : Integrable (fun x => z x^2) μ)
    {c : ℝ} (hc : 0<c) (hM : 2*c≤∫ x,z x ∂μ)
    (hQ : (∫ x,z x^2 ∂μ)≤3072*c^2) :
    (1/3072:ℝ)≤μ.real {x | c<z x} := by
  let E := {x | c<z x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hz
  let R := 3072*c
  have hR : 0<R := by dsimp [R]; positivity
  let g := E.indicator (fun _ => R/2)
  have hgi : Integrable g μ := (integrable_const _).indicator hE
  have hh : ∀ x,z x≤c + (z x^2)/(2*R)+g x := by
    intro x
    by_cases hx : x∈E
    · rw [show g x=R/2 from indicator_of_mem hx _]
      have haux : z x≤z x^2/(2*R)+R/2 := by
        have hsq := sq_nonneg (z x-R)
        have e : (R/2:ℝ) = R^2/(2*R) := by field_simp
        rw [e, ←add_div]
        apply (le_div_iff₀ (by positivity : 0<2*R)).2
        nlinarith
      linarith
    · rw [show g x=0 from indicator_of_notMem hx _]
      have hx' : z x≤c := le_of_not_gt hx
      have hn : 0≤z x^2/(2*R) := by positivity
      linarith
  have hhi := integral_mono hzi (((integrable_const c).add (hz2.div_const (2*R))).add hgi) hh
  change (∫ x,z x ∂μ) ≤ ∫ x,(c + z x^2/(2*R))+g x ∂μ at hhi
  have hsplit : (∫ x,(c + z x^2/(2*R))+g x ∂μ) =
      (∫ x,c + z x^2/(2*R) ∂μ) + ∫ x,g x ∂μ :=
    integral_add ((integrable_const c).add (hz2.div_const (2*R))) hgi
  have hsplit2 : (∫ x,c + z x^2/(2*R) ∂μ) =
      (∫ _ : Ω,c ∂μ)+(∫ x,z x^2/(2*R) ∂μ) :=
    integral_add (integrable_const c) (hz2.div_const (2*R))
  rw [hsplit,hsplit2,integral_const,integral_div,show g=E.indicator (fun _=>R/2) from rfl,
    integral_indicator hE,setIntegral_const,measureReal_univ_eq_one] at hhi
  simp only [smul_eq_mul,one_mul] at hhi
  have hdivide : (∫ x,z x^2 ∂μ)/(2*R)≤c/2 := by
    apply (div_le_iff₀ (by positivity : 0<2*R)).2
    dsimp [R]
    linarith
  have hlast : c/2≤μ.real E*(R/2) := by linarith
  have he : c*(1/3072:ℝ)≤c*μ.real E := by dsimp [R] at hlast; linarith
  exact le_of_mul_le_mul_left he hc

end ZwartRough
