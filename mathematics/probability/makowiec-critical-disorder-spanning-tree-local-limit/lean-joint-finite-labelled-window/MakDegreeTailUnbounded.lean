import MakTransportTails
open MeasureTheory Finset
open scoped ENNReal
namespace MakWindow
open WiredTransfer (Network)
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
structure FiniteStars (N : Network V E) where
  inc : V→Finset E
  exactInc : ∀ i e,e∈inc i ↔ N.head e=i ∨ N.tail e=i
theorem finite_stars_other_iff (N : Network V E) (T : FiniteStars N) (i j : V) (e : E) :
    (e∈T.inc i ∧ other N i e=j) ↔
      (N.head e=i ∧ N.tail e=j) ∨ (N.tail e=i ∧ N.head e=j) := by
  rw [T.exactInc]
  unfold other
  split_ifs <;> grind
theorem finite_stars_degree_deleted_incident_bound
    (N : Network V E) (P : FiniteStars N) (M : ℕ) (x : V)
    (hC : ∀ e, N.conductance e ≤ 1) :
    (∑ e ∈ P.inc x, if M < (P.inc x).card ∨ M < (P.inc (other N x e)).card
       then ENNReal.ofReal (N.conductance e) else 0) ≤
      (if M < (P.inc x).card then ((P.inc x).card : ℝ≥0∞) else 0) +
        ∑ e ∈ P.inc x, if M < (P.inc (other N x e)).card then (1:ℝ≥0∞) else 0 := by
  have hterm (e) :
      (if M < (P.inc x).card ∨ M < (P.inc (other N x e)).card
        then ENNReal.ofReal (N.conductance e) else 0) ≤
      (if M < (P.inc x).card then (1:ℝ≥0∞) else 0) +
        (if M < (P.inc (other N x e)).card then (1:ℝ≥0∞) else 0) := by
    have hs : ENNReal.ofReal (N.conductance e) ≤ 1 :=
      (ENNReal.ofReal_le_ofReal (hC e)).trans_eq ENNReal.ofReal_one
    by_cases h : M < (P.inc x).card <;> by_cases hk : M < (P.inc (other N x e)).card <;>
      simp [h,hk,hs]
    exact hs.trans le_add_self
  refine (sum_le_sum fun e _ => hterm e).trans_eq ?_
  rw [sum_add_distrib]
  by_cases h : M < (P.inc x).card <;> simp [h]

variable {U : Ω→Type*} [∀ ω,DecidableEq (U ω)]
noncomputable def finiteStarsNeighborBadMass (N : ∀ ω, Network V (U ω)) (P : ∀ ω, FiniteStars (N ω))
    (D : ℕ) (ω : Ω) (i j : V) : ℝ≥0∞ :=
  ∑ e∈(P ω).inc i, if other (N ω) i e=j ∧ D < ((P ω).inc j).card then 1 else 0

theorem finite_stars_neighborBad_out (N : ∀ ω, Network V (U ω)) (P : ∀ ω, FiniteStars (N ω))
    (D : ℕ) (ω : Ω) (i : V) :
    (∑' j, finiteStarsNeighborBadMass N P D ω i j) =
      ∑ e∈(P ω).inc i, if D < ((P ω).inc (other (N ω) i e)).card then 1 else 0 := by
  classical
  unfold finiteStarsNeighborBadMass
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

theorem finite_stars_neighborBad_in (N : ∀ ω, Network V (U ω)) (P : ∀ ω, FiniteStars (N ω))
    (D : ℕ) (ω : Ω) (j : V) :
    (∑' i, finiteStarsNeighborBadMass N P D ω i j) =
      if D < ((P ω).inc j).card then (((P ω).inc j).card:ℝ≥0∞) else 0 := by
  classical
  by_cases h : D<((P ω).inc j).card
  · simp only [finiteStarsNeighborBadMass,h,and_true,if_true]
    simp_rw [show ∀ i, (∑ e∈(P ω).inc i,
      if other (N ω) i e=j then (1:ℝ≥0∞) else 0) =
        ∑' e : U ω, if e∈(P ω).inc i ∧ other (N ω) i e=j then 1 else 0 from by
      intro i
      rw [tsum_eq_sum (s := (P ω).inc i)]
      · apply sum_congr rfl; intro e he; simp [he]
      · intro e he; simp [he], finite_stars_other_iff (N ω) (P ω)]
    rw [ENNReal.tsum_comm]
    rw [tsum_eq_sum (s := (P ω).inc j)]
    · trans ∑ e∈(P ω).inc j, (1:ℝ≥0∞)
      · apply sum_congr rfl
        intro e he
        change (∑' i, if (N ω).head e=i ∧ (N ω).tail e=j ∨
          (N ω).tail e=i ∧ (N ω).head e=j then (1:ℝ≥0∞) else 0) = 1
        have hEq (i : V) : (N ω).head e=i ∧ (N ω).tail e=j ∨
          (N ω).tail e=i ∧ (N ω).head e=j ↔ i=other (N ω) j e := by
          have hh := finite_stars_other_iff (N ω) (P ω) j i e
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
  · simp [finiteStarsNeighborBadMass,h]

theorem finite_stars_expected_degree_delete (μ : Measure Ω)
    (N : ∀ ω, Network V (U ω)) (P : ∀ ω, FiniteStars (N ω)) (root : Ω → V)
    (D : ℕ) (hC : ∀ ω e, (N ω).conductance e ≤ 1)
    (hm : Measurable (fun ω => if D<((P ω).inc (root ω)).card then
      (((P ω).inc (root ω)).card:ℝ≥0∞) else 0))
    (hMTP : (∫⁻ ω,∑' j, finiteStarsNeighborBadMass N P D ω (root ω) j ∂μ) =
      ∫⁻ ω,∑' i, finiteStarsNeighborBadMass N P D ω i (root ω) ∂μ) :
    (∫⁻ ω, ∑ e ∈ (P ω).inc (root ω),
      if D < ((P ω).inc (root ω)).card ∨
        D < ((P ω).inc (other (N ω) (root ω) e)).card
      then ENNReal.ofReal ((N ω).conductance e) else 0 ∂μ) ≤
      2*(∫⁻ ω, if D<((P ω).inc (root ω)).card then
        (((P ω).inc (root ω)).card:ℝ≥0∞) else 0 ∂μ) := by
  let g : Ω → ℝ≥0∞ := fun ω => if D<((P ω).inc (root ω)).card then
    (((P ω).inc (root ω)).card:ℝ≥0∞) else 0
  calc
    _ ≤ ∫⁻ ω, g ω + ∑' j, finiteStarsNeighborBadMass N P D ω (root ω) j ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [finite_stars_neighborBad_out]
      exact finite_stars_degree_deleted_incident_bound (N ω) (P ω) D (root ω) (hC ω)
    _ = (∫⁻ ω,g ω ∂μ) + ∫⁻ ω,∑' j, finiteStarsNeighborBadMass N P D ω (root ω) j ∂μ :=
      lintegral_add_left hm _
    _ = _ := by
      rw [hMTP]
      simp only [finite_stars_neighborBad_in]
      exact (two_mul (∫⁻ ω,g ω ∂μ)).symm

end MakWindow
