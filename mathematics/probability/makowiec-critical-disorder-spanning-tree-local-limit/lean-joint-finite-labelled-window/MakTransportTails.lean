import MakDegreeTransport
import MakEndpointTransport
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory Finset
open scoped ENNReal
namespace MakWindow
open WiredTransfer (Network)
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

noncomputable def neighborBadMass (N : Ω → Network V E) (P : ∀ ω, BoundedIncidence (N ω))
    (D : ℕ) (ω : Ω) (i j : V) : ℝ≥0∞ :=
  ∑ e∈(P ω).inc i, if other (N ω) i e=j ∧ D < ((P ω).inc j).card then 1 else 0

theorem neighborBad_out (N : Ω → Network V E) (P : ∀ ω, BoundedIncidence (N ω))
    (D : ℕ) (ω : Ω) (i : V) :
    (∑' j, neighborBadMass N P D ω i j) =
      ∑ e∈(P ω).inc i, if D < ((P ω).inc (other (N ω) i e)).card then 1 else 0 := by
  classical
  unfold neighborBadMass
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply sum_congr rfl
  intro e _
  by_cases h : D < ((P ω).inc (other (N ω) i e)).card
  · rw [tsum_eq_single (other (N ω) i e)]
    · simp [h]
    · intro j hj
      simp [Ne.symm hj]
  · simp only [if_neg h]
    have hz (j) : ¬(other (N ω) i e=j ∧ D < ((P ω).inc j).card) := by
      rintro ⟨rfl,hh⟩
      exact h hh
    simp [hz]

theorem neighborBad_in (N : Ω → Network V E) (P : ∀ ω, BoundedIncidence (N ω))
    (D : ℕ) (ω : Ω) (j : V) :
    (∑' i, neighborBadMass N P D ω i j) =
      if D < ((P ω).inc j).card then (((P ω).inc j).card:ℝ≥0∞) else 0 := by
  classical
  by_cases h : D<((P ω).inc j).card
  · simp only [neighborBadMass,h,and_true,if_true]
    simp_rw [show ∀ i, (∑ e∈(P ω).inc i,
      if other (N ω) i e=j then (1:ℝ≥0∞) else 0) =
        ∑' e : E, if e∈(P ω).inc i ∧ other (N ω) i e=j then 1 else 0 from by
      intro i
      rw [tsum_eq_sum (s := (P ω).inc i)]
      · apply sum_congr rfl; intro e he; simp [he]
      · intro e he; simp [he], other_iff (N ω) (P ω)]
    rw [ENNReal.tsum_comm]
    rw [tsum_eq_sum (s := (P ω).inc j)]
    · trans ∑ e∈(P ω).inc j, (1:ℝ≥0∞)
      · apply sum_congr rfl
        intro e he
        change (∑' i, if (N ω).head e=i ∧ (N ω).tail e=j ∨
          (N ω).tail e=i ∧ (N ω).head e=j then (1:ℝ≥0∞) else 0) = 1
        have hEq (i : V) : (N ω).head e=i ∧ (N ω).tail e=j ∨
          (N ω).tail e=i ∧ (N ω).head e=j ↔ i=other (N ω) j e := by
          have hh := other_iff (N ω) (P ω) j i e
          simp only [he,true_and] at hh
          rw [eq_comm (a := other (N ω) j e) (b := i)] at hh
          tauto
        simp_rw [hEq]
        simp
      · simp
    · intro e he
      have hn : ¬((N ω).head e=j ∨ (N ω).tail e=j) := fun hh => he ((P ω).exactInc j e |>.mpr hh)
      push_neg at hn
      simp [hn.1,hn.2]
  · simp [neighborBadMass,h]

theorem expected_degree_delete (μ : Measure Ω)
    (N : Ω → Network V E) (P : ∀ ω, BoundedIncidence (N ω)) (root : Ω → V)
    (D : ℕ) (hC : ∀ ω e, (N ω).conductance e ≤ 1)
    (hm : Measurable (fun ω => if D<((P ω).inc (root ω)).card then
      (((P ω).inc (root ω)).card:ℝ≥0∞) else 0))
    (hMTP : (∫⁻ ω,∑' j, neighborBadMass N P D ω (root ω) j ∂μ) =
      ∫⁻ ω,∑' i, neighborBadMass N P D ω i (root ω) ∂μ) :
    (∫⁻ ω, ∑ e ∈ (P ω).inc (root ω),
      if D < ((P ω).inc (root ω)).card ∨
        D < ((P ω).inc (other (N ω) (root ω) e)).card
      then ENNReal.ofReal ((N ω).conductance e) else 0 ∂μ) ≤
      2*(∫⁻ ω, if D<((P ω).inc (root ω)).card then
        (((P ω).inc (root ω)).card:ℝ≥0∞) else 0 ∂μ) := by
  let g : Ω → ℝ≥0∞ := fun ω => if D<((P ω).inc (root ω)).card then
    (((P ω).inc (root ω)).card:ℝ≥0∞) else 0
  calc
    _ ≤ ∫⁻ ω, g ω + ∑' j, neighborBadMass N P D ω (root ω) j ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [neighborBad_out]
      exact degree_deleted_incident_bound (N ω) (P ω) D (root ω) (hC ω)
    _ = (∫⁻ ω,g ω ∂μ) + ∫⁻ ω,∑' j, neighborBadMass N P D ω (root ω) j ∂μ :=
      lintegral_add_left hm _
    _ = _ := by
      rw [hMTP]
      simp only [neighborBad_in]
      exact (two_mul (∫⁻ ω,g ω ∂μ)).symm

end MakWindow
