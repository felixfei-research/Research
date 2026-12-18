import GibbsStationary
import Mathlib.Logic.Function.Iterate
open scoped BigOperators
namespace GibbsFit.Binary
variable {N : ℕ}
noncomputable def flip (i : Fin N) (u : Fin N → Bool) : Fin N → Bool :=
  Function.update u i (!u i)
theorem flip_at (i : Fin N) (u : Fin N → Bool) : flip i u i = !u i := by simp [flip]
theorem flip_off {i j : Fin N} (h : j ≠ i) (u : Fin N → Bool) : flip i u j = u j := by
  simp [flip, Function.update_of_ne h]
theorem flip_involutive (i : Fin N) : Function.Involutive (flip i) := by
  intro u
  funext j
  by_cases hj : j=i
  · subst j; simp [flip_at]
  · rw [flip_off hj,flip_off hj]

noncomputable def weightedEvent (E : (Fin N → Bool) → ℝ)
    (A : (Fin N → Bool) → Prop) : ℝ := by
  classical
  exact ∑ u, if A u then Real.exp (-E u) else 0

theorem weightedEvent_nonneg (E : (Fin N → Bool) → ℝ) (A : (Fin N → Bool) → Prop) :
    0 ≤ weightedEvent E A := by
  classical
  apply Finset.sum_nonneg
  intro u _
  split <;> simp [(Real.exp_pos (-E u)).le]

noncomputable def logistic (b : ℝ) := Real.exp b/(1+Real.exp b)
theorem logistic_pos (b : ℝ) : 0 < logistic b := div_pos (Real.exp_pos _) (by positivity)
theorem logistic_lt_one (b : ℝ) : logistic b < 1 := by
  unfold logistic
  apply (div_lt_iff₀ (by positivity)).2
  linarith

theorem finite_Gibbs_one_coordinate_dual (E : (Fin N → Bool) → ℝ)
    (i : Fin N) (A : (Fin N → Bool) → Prop) (b : ℝ)
    (hA : ∀ u, A (flip i u) ↔ A u)
    (hE : ∀ u, u i = true → E (flip i u)-E u ≤ b) :
    weightedEvent E (fun u => A u ∧ u i=true) ≤ logistic b * weightedEvent E A := by
  classical
  let Pos := weightedEvent E (fun u => A u ∧ u i=true)
  let Neg := weightedEvent E (fun u => A u ∧ u i=false)
  have hparts : weightedEvent E A = Pos+Neg := by
    unfold weightedEvent
    dsimp only [Pos,Neg,weightedEvent]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    cases hu : u i <;> simp [hu]
  have hPN : Pos ≤ Real.exp b*Neg := by
    dsimp only [Pos,Neg,weightedEvent]
    let es : (Fin N → Bool) ≃ (Fin N → Bool) :=
      ⟨flip i, flip i, flip_involutive i, flip_involutive i⟩
    rw [← Equiv.sum_comp es,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    have ht : (flip i u) i = !u i := flip_at i u
    have hinv := flip_involutive i u
    by_cases ha : A u
    · cases hu : u i with
      | false =>
        have hup : (flip i u) i = true := by simp [ht,hu]
        have h := hE (flip i u) hup
        rw [hinv] at h
        simp only [es, Equiv.coe_fn_mk, hA,ha,hup,hu,and_self,if_true]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      | true =>
        have hup : (flip i u) i = false := by simp [ht,hu]
        simp [es,hup,hu]
    · simp [es,hA,ha]
  change Pos ≤ _
  rw [hparts,logistic,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+Real.exp b)]
  linarith

theorem finite_Gibbs_all_plus_bound (E : (Fin N → Bool) → ℝ) (b : ℝ)
    (hE : ∀ i u, u i=true → E (flip i u)-E u ≤ b) (I : Finset (Fin N)) :
    weightedEvent E (fun u => ∀ i ∈ I, u i=true) ≤
      (logistic b)^I.card * weightedEvent E (fun _ => True) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hA (u : Fin N → Bool) :
        (∀ j ∈ I, flip i u j=true) ↔ ∀ j ∈ I, u j=true := by
      constructor <;> intro h j hj
      · have he : j ≠ i := fun hx => hi (hx ▸ hj)
        simpa [flip_off he] using h j hj
      · have he : j ≠ i := fun hx => hi (hx ▸ hj)
        simpa [flip_off he] using h j hj
    have h := finite_Gibbs_one_coordinate_dual E i (fun u => ∀ j ∈ I,u j=true) b hA (hE i)
    have h' : (fun u : Fin N → Bool => ∀ j ∈ insert i I,u j=true) =
        (fun u => (∀ j ∈ I,u j=true) ∧ u i=true) := by
      funext u
      apply propext
      constructor
      · intro h
        exact ⟨fun j hj => h j (Finset.mem_insert_of_mem hj),h i (Finset.mem_insert_self _ _)⟩
      · rintro ⟨h,hh⟩ j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hh
        · exact h j hj
    rw [h',Finset.card_insert_of_notMem hi,pow_succ']
    calc
      _ ≤ logistic b * weightedEvent E (fun u => ∀ j ∈ I,u j=true) := h
      _ ≤ logistic b * ((logistic b)^I.card * weightedEvent E (fun _ => True)) :=
        mul_le_mul_of_nonneg_left ih (logistic_pos b).le
      _ = _ := by ring
end GibbsFit.Binary
