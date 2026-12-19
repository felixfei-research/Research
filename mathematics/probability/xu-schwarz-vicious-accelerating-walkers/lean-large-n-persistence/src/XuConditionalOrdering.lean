import XuGridIteration
import Mathlib.Data.Finset.Sort
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace XuLargeN

def occurrenceSubset {Ω : Type*} {n l : ℕ}
    (X : ℕ → Ω → Fin n → ℝ) (R : ℝ) (j : ℕ)
    (S : {S : Finset (Fin n) // S.card = l}) : Set Ω :=
  {ω | (fun i : Fin l => X j ω (S.1.orderEmbOfFin S.2 i)) ∈ orderedBox R (Equiv.refl (Fin l))}

def cheapOrderedSample {Ω : Type*} {n : ℕ} (X : ℕ → Ω → Fin n → ℝ)
    (l : ℕ) (R : ℝ) (j : ℕ) : Set Ω :=
  ⋃ S : {S : Finset (Fin n) // S.card = l}, occurrenceSubset X R j S

theorem physical_ordered_occupancy_mem {Ω : Type*} {n : ℕ} (X : ℕ → Ω → Fin n → ℝ)
    (l : ℕ) (R : ℝ) (j : ℕ) (ω : Ω) (horder : StrictMono (X j ω))
    (hcount : ∃ S : Finset (Fin n), l ≤ S.card ∧ ∀ i ∈ S, X j ω i ∈ Icc (-R) R) :
    ω ∈ cheapOrderedSample X l R j := by
  obtain ⟨S,hc,hR⟩ := hcount
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hc
  apply mem_iUnion.mpr
  refine ⟨⟨T,hT⟩, ?_⟩
  exact ⟨fun i => hR _ (hTS (T.orderEmbOfFin_mem hT i)),
    horder.comp (T.orderEmbOfFin hT).strictMono⟩

theorem gaussian_occurrence_integrated_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {l : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (R : ℝ)
    (a : Ω → Fin l → ℝ) (A E : Set Ω)
    (hLaw : μ (E ∩ A) =
      ∫⁻ ω in A, Measure.pi (fun i => gaussianReal (a ω i) v)
        (orderedBox R (Equiv.refl (Fin l))) ∂μ) :
    μ (E ∩ A) ≤
      (((ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*R))^l) /
        (l.factorial : ℝ≥0∞))*μ A := by
  rw [hLaw]
  rw [← Measure.restrict_apply_univ (μ := μ) A]
  rw [← lintegral_const]
  apply lintegral_mono
  intro ω
  have h := ordered_independent_gaussian (a ω) hv R
  have hp : (l.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero l)
  have ht : (l.factorial : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [mul_comm] at h
  exact (ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl ht)).2 h


theorem conditional_cheap_ordered_sample {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n l : ℕ} (X : ℕ → Ω → Fin n → ℝ) (R : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (j : ℕ) (A : Set Ω)
    (a : (S : {S : Finset (Fin n) // S.card = l}) → Ω → Fin l → ℝ)
    (hLaw : ∀ S, μ (occurrenceSubset X R j S ∩ A) =
      ∫⁻ ω in A, Measure.pi (fun i => gaussianReal (a S ω i) v)
        (orderedBox R (Equiv.refl (Fin l))) ∂μ) :
    μ (cheapOrderedSample X l R j ∩ A) ≤
      (2^n * (((ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*R))^l) /
        (l.factorial : ℝ≥0∞)))*μ A := by
  classical
  let Q := (((ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*R))^l) /
        (l.factorial : ℝ≥0∞))
  have he : cheapOrderedSample X l R j ∩ A =
      ⋃ S : {S : Finset (Fin n) // S.card = l}, occurrenceSubset X R j S ∩ A := by
    unfold cheapOrderedSample
    exact iUnion_inter A _
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  have hc : Fintype.card {S : Finset (Fin n) // S.card = l} ≤ 2^n := by
    calc
      _ ≤ Fintype.card (Finset (Fin n)) := Fintype.card_le_of_injective _ Subtype.val_injective
      _ = _ := by simp
  calc
    _ ≤ ∑' _S : {S : Finset (Fin n) // S.card = l}, Q*μ A :=
      ENNReal.tsum_le_tsum (fun S => gaussian_occurrence_integrated_bound μ hv R (a S) A _ (hLaw S))
    _ = (Fintype.card {S : Finset (Fin n) // S.card = l} : ℝ≥0∞)*(Q*μ A) := by
      rw [tsum_fintype]; simp [nsmul_eq_mul]
    _ ≤ 2^n*(Q*μ A) := mul_le_mul_right' (by exact_mod_cast hc) _
    _ = _ := by rw [mul_assoc]

end XuLargeN
