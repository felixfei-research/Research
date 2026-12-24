import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Forward Tonelli for a weighted section
The weight, state update, and continuation are three independently measurable
maps. This interface uses a forward measure-preserving map only, without
unfolding a recursive continuation or identifying an inverse coordinate map.
-/

open MeasureTheory
open scoped ENNReal

namespace CriticalRange

noncomputable section

variable {A B C D : Type*}

/-- The joint integrand for a current weight, state update, and continuation. -/
def hlyWeightedSection (K : A → ℝ) (X : A → C) (W : C × B → ℝ) :
    A × B → ℝ≥0∞ :=
  fun q => ENNReal.ofReal (K q.1 * W (X q.1, q.2))

theorem hly_weighted_section_apply (K : A → ℝ) (X : A → C) (W : C × B → ℝ)
    (a : A) (b : B) :
    hlyWeightedSection K X W (a, b) = ENNReal.ofReal (K a * W (X a, b)) :=
  rfl

variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- Take a literal fixed-state section of a joint measurable map. -/
theorem hly_measurable_fixed_left (a : A) (f : A × B → C) (hf : Measurable f) :
    Measurable (fun b : B => f (a, b)) := by
  have hconst : Measurable (fun _ : B => a) := measurable_const
  have hid : Measurable (fun b : B => b) := measurable_id
  exact hf.comp (hconst.prodMk hid)

theorem hly_weighted_section_measurable (K : A → ℝ) (X : A → C) (W : C × B → ℝ)
    (hK : Measurable K) (hX : Measurable X) (hW : Measurable W) :
    Measurable (hlyWeightedSection K X W) := by
  have hfst : Measurable (Prod.fst : A × B → A) := measurable_fst
  have hsnd : Measurable (Prod.snd : A × B → B) := measurable_snd
  have hK₁ : Measurable (fun q : A × B => K q.1) := hK.comp hfst
  have hX₁ : Measurable (fun q : A × B => X q.1) := hX.comp hfst
  have hX₂ : Measurable (fun q : A × B => (X q.1, q.2)) := hX₁.prodMk hsnd
  have hW₁ : Measurable (fun q : A × B => W (X q.1, q.2)) := hW.comp hX₂
  have hpair : Measurable (fun q : A × B => (K q.1, W (X q.1, q.2))) :=
    hK₁.prodMk hW₁
  have hmul : Continuous (fun q : ℝ × ℝ => q.1 * q.2) :=
    continuous_fst.mul continuous_snd
  exact ENNReal.measurable_ofReal.comp (hmul.measurable.comp hpair)

variable [MeasurableSpace D]

/-- Apply transport and Tonelli in the forward direction to the same integrand. -/
theorem hly_weighted_section_forward_lintegral
    (ρ : Measure D) (μ : Measure A) (ν : Measure B) [SFinite ν]
    (e : D → A × B) (he : MeasurePreserving e ρ (μ.prod ν))
    (K : A → ℝ) (X : A → C) (W : C × B → ℝ)
    (hK : Measurable K) (hX : Measurable X) (hW : Measurable W) :
    (∫⁻ z, hlyWeightedSection K X W (e z) ∂ρ) =
      ∫⁻ a, ∫⁻ b, hlyWeightedSection K X W (a, b) ∂ν ∂μ := by
  have hF : Measurable (hlyWeightedSection K X W) :=
    hly_weighted_section_measurable K X W hK hX hW
  calc
    _ = ∫⁻ q, hlyWeightedSection K X W q ∂(μ.prod ν) := he.lintegral_comp hF
    _ = _ := lintegral_prod (hlyWeightedSection K X W) hF.aemeasurable

end

end CriticalRange
