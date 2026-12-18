import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open Set Filter MeasureTheory
namespace FermionSign
theorem pair_rigidity (a b : ℝ)
    (h : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ (t+a)*(t+b)) : a=b := by
  have excludes (x y : ℝ) (hxy : x<y)
      (hh : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ (t+x)*(t+y)) : False := by
    have hm : volume (Ioo (-y) (-x)) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
    have he : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo (-y) (-x) :=
      hh.mono (fun t ht hit => (not_lt_of_ge ht)
        (mul_neg_of_neg_of_pos (by linarith [hit.2]) (by linarith [hit.1])))
    exact hm (by simpa only [not_not, setOf_mem_eq] using ae_iff.mp he)
  rcases lt_trichotomy a b with hab|hab|hab
  · exact False.elim (excludes a b hab h)
  · exact hab
  · exact False.elim (excludes b a hab (by simpa only [mul_comm] using h))

theorem essential_constancy {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (r : Y → ℝ) (_hr : Measurable r)
    (h : ∀ᵐ y ∂μ, ∀ᵐ y' ∂μ, ∀ᵐ t ∂(volume : Measure ℝ),
          0 ≤ (t+r y)*(t+r y')) :
    ∃ c : ℝ, ∀ᵐ y ∂μ, r y=c := by
  have ha : ∀ᵐ y ∂μ, ∀ᵐ y' ∂μ, r y'=r y :=
    h.mono (fun y hy => hy.mono (fun y' hy' => (pair_rigidity _ _ hy').symm))
  obtain ⟨y,hy⟩ := ha.exists
  exact ⟨r y,hy⟩

theorem product_essential_constancy {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (hr : Measurable r)
    (h : ∀ᵐ z ∂μ.prod (μ.prod (volume : Measure ℝ)),
      0 ≤ (z.2.2+r z.1)*(z.2.2+r z.2.1)) :
    ∃ c : ℝ, ∀ᵐ y ∂μ, r y=c := by
  apply essential_constancy μ r hr
  exact (Measure.ae_ae_of_ae_prod h).mono (fun y hy => Measure.ae_ae_of_ae_prod hy)
#print axioms product_essential_constancy
#print axioms essential_constancy
end FermionSign
