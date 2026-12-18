import NashCross
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
namespace NishimoriOrder
open Finset ProbabilityTheory MeasureTheory Function Set
open scoped BigOperators NNReal ENNReal

variable {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem gaussian_split_actual {E : Type*} [Fintype E] (m : E → ℝ) (P : E→Prop) [DecidablePred P] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => ℝ) P) (gaussianVector m)
      ((gaussianVector (fun e : Subtype P => m e.val)).prod
        (gaussianVector (fun e : {i // ¬P i} => m e.val))) :=
  measurePreserving_piEquivPiSubtypeProd (fun e => gaussianReal (m e) 1) P

theorem measure_conditional_event_bound {E : Type*} [Fintype E]
    (m : E→ℝ) (S : Set (Ω × (E → ℝ))) (hS : MeasurableSet S) {q : ℝ} (hq : 0≤q)
    (hrow : ∀ x : Ω, (gaussianVector m).real ((fun y => (x,y)) ⁻¹' S) ≤ q) :
    (μ.prod (gaussianVector m)).real S ≤ q := by
  apply (ENNReal.ofReal_le_ofReal_iff hq).mp
  rw [ofReal_measureReal,Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal q ∂μ := by
      apply lintegral_mono
      intro x
      change (gaussianVector m) ((fun y => (x,y)) ⁻¹' S) ≤ ENNReal.ofReal q
      rw [← ofReal_measureReal (μ:=gaussianVector m) (s:=(fun y => (x,y)) ⁻¹' S)]
      exact ENNReal.ofReal_le_ofReal (hrow x)
    _ = _ := by simp

variable [MeasurableSpace I] [MeasurableSpace J]

/-- Integrating the conditional tail across the actual independent past/fresh product.
Child data may vary arbitrarily with the past; no conditional Gaussian bound is assumed.
This is the good-good mis-sign event, with ties safely counted against success. -/
theorem integrated_good_cross_tail {α β U ℓ σ : ℝ}
    (hα : 0≤α) (hβ : 0≤β) (hU : 0<U) (hℓ : 0<ℓ) (hσ : 0<σ)
    (hI : (Fintype.card I:ℝ)=ℓ) (hJ : (Fintype.card J:ℝ)=ℓ)
    (r : I×J → ℝ) (hr : ∀ e, 0<r e ∧ r e≤U)
    (a : Ω → Spin I) (b : Ω → Spin J) (A B : Ω → Bool)
    (x : Spin I) (z : Spin J)
    (hA : ∀ i, Measurable (fun ω => sign (a ω i))) (hB : ∀ j, Measurable (fun ω => sign (b ω j)))
    (hAc : Measurable (sign ∘ A)) (hBc : Measurable (sign ∘ B)) :
    (μ.prod (gaussianVector (crossMean α β r x z))).real {w |
      ℓ*σ≤corrOverlap (a w.1) x (A w.1) ∧ ℓ*σ≤corrOverlap (b w.1) z (B w.1) ∧
        (∑ e, crossCoeff α r (a w.1) (b w.1) (A w.1) (B w.1) e*w.2 e)≤0} ≤
       Real.exp (-(2*β*ℓ^2*σ^2)^2/(2*(ℓ^2*U^α))) := by
  let S : Set (Ω × ((I×J) → ℝ)) := {w |
      ℓ*σ≤corrOverlap (a w.1) x (A w.1) ∧ ℓ*σ≤corrOverlap (b w.1) z (B w.1) ∧
        (∑ e, crossCoeff α r (a w.1) (b w.1) (A w.1) (B w.1) e*w.2 e)≤0}
  have h₁ : Measurable (fun ω => corrOverlap (a ω) x (A ω)) := by
    unfold corrOverlap
    exact Finset.measurable_sum _ (fun i _ => (hAc.mul (hA i)).mul_const _)
  have h₂ : Measurable (fun ω => corrOverlap (b ω) z (B ω)) := by
    unfold corrOverlap
    exact Finset.measurable_sum _ (fun i _ => (hBc.mul (hB i)).mul_const _)
  have h₃ : Measurable (fun w : Ω × ((I×J)→ℝ) =>
      ∑ e, crossCoeff α r (a w.1) (b w.1) (A w.1) (B w.1) e*w.2 e) := by
    apply Finset.measurable_sum _
    intro e _
    unfold crossCoeff
    exact (((measurable_const.mul (hAc.mul (hA e.1))).mul (hBc.mul (hB e.2))).comp measurable_fst).mul
      ((measurable_pi_apply e).comp measurable_snd)
  have hS : MeasurableSet S := (measurableSet_le measurable_const (h₁.comp measurable_fst)).inter
    ((measurableSet_le measurable_const (h₂.comp measurable_fst)).inter
      (measurableSet_le h₃ measurable_const))
  apply measure_conditional_event_bound _ _ hS (Real.exp_pos _).le
  intro ω
  by_cases good : ℓ*σ≤corrOverlap (a ω) x (A ω) ∧ ℓ*σ≤corrOverlap (b ω) z (B ω)
  · have E : (fun y => (ω,y)) ⁻¹' S =
      {y | (∑ e, crossCoeff α r (a ω) (b ω) (A ω) (B ω) e*y e)≤0} := by
      ext y
      simp [S,good.1,good.2]
    rw [E]
    exact actual_two_child_corrected_weak_tail hα hβ hU hℓ hσ hI hJ r hr
      (a ω) (b ω) (A ω) (B ω) x z good.1 good.2
  · have E : (fun y => (ω,y)) ⁻¹' S = ∅ := by
      ext y
      simp only [Set.mem_preimage,S, mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun h => good ⟨h.1,h.2.1⟩
    rw [E]
    simpa using (Real.exp_pos (-(2*β*ℓ^2*σ^2)^2/(2*(ℓ^2*U^α)))).le

#print axioms integrated_good_cross_tail
