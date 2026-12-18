import GibbsPeriodicTarget
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {N : ℕ}
theorem finite_Gibbs_coordinate_upper_all (E : (Fin N → Bool)→ℝ) (i : Fin N)
    (A : (Fin N → Bool)→Prop) (b : ℝ)
    (hA : ∀ u, A (flip i u) ↔ A u)
    (hE : ∀ u, E (flip i u)-E u ≤ b) (a : Bool) :
    weightedEvent E (fun u => A u ∧ u i=a) ≤ logistic b * weightedEvent E A := by
  classical
  cases a with
  | true => exact finite_Gibbs_one_coordinate_dual E i A b hA (fun u _ => hE u)
  | false =>
    let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
      ⟨flip i,flip i,flip_involutive i,flip_involutive i⟩
    let E' := E ∘ e
    have he : ∀ u, u i = true → E' (flip i u)-E' u ≤ b := by
      intro u hu
      exact hE (flip i u)
    have hp := finite_Gibbs_one_coordinate_dual E' i A b hA he
    have hA₀ : weightedEvent E' A=weightedEvent E A := by
      unfold weightedEvent
      rw [← Equiv.sum_comp e (fun u=> if A u then Real.exp (-E u) else 0)]
      apply Finset.sum_congr rfl
      intro u _
      simp [E',e,hA]
    have hAf : weightedEvent E' (fun u => A u ∧ u i=true) =
        weightedEvent E (fun u=>A u ∧ u i=false) := by
      unfold weightedEvent
      let g (u : Fin N→Bool) := @ite ℝ (A u ∧ u i=false) (Classical.propDecidable _)
        (Real.exp (-E u)) 0
      calc
        _ = ∑ u, g (e u) := by
          apply Finset.sum_congr rfl
          intro u _
          cases h : u i <;> simp [E',e,g,hA,flip_at,h]
        _ = _ := Equiv.sum_comp e g
    rwa [hA₀,hAf] at hp

theorem finite_Gibbs_coordinate_lower_all (E : (Fin N → Bool)→ℝ) (i : Fin N)
    (A : (Fin N → Bool)→Prop) (b : ℝ)
    (hA : ∀ u, A (flip i u) ↔ A u)
    (hE : ∀ u, E (flip i u)-E u ≤ b) (a : Bool) :
    (1-logistic b)*weightedEvent E A ≤ weightedEvent E (fun u => A u ∧ u i=a) := by
  classical
  have hu := finite_Gibbs_coordinate_upper_all E i A b hA hE (!a)
  have hp : weightedEvent E A =
      weightedEvent E (fun u => A u ∧ u i=a) + weightedEvent E (fun u => A u ∧ u i=(!a)) := by
    unfold weightedEvent
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    cases a <;> cases h : u i <;> simp [h]
  linarith

theorem finite_Gibbs_word_lower (E : (Fin N → Bool)→ℝ) (b : ℝ)
    (hE : ∀ i u,E (flip i u)-E u ≤ b) (v : Fin N → Bool) (I : Finset (Fin N)) :
    (1-logistic b)^I.card * weightedEvent E (fun _=>True) ≤
      weightedEvent E (fun u => ∀ i∈I,u i=v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hA (u : Fin N → Bool) :
        (∀ j ∈ I, flip i u j=v j) ↔ ∀ j ∈ I, u j=v j := by
      constructor <;> intro h j hj
      · have he : j ≠ i := fun hx => hi (hx ▸ hj)
        simpa [flip_off he] using h j hj
      · have he : j ≠ i := fun hx => hi (hx ▸ hj)
        simpa [flip_off he] using h j hj
    have h := finite_Gibbs_coordinate_lower_all E i (fun u => ∀ j∈I,u j=v j) b hA (hE i) (v i)
    have h' : (fun u : Fin N→Bool => ∀ j∈insert i I,u j=v j) =
        (fun u => (∀ j∈I,u j=v j) ∧ u i=v i) := by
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
      _ = (1-logistic b)*((1-logistic b)^I.card * weightedEvent E (fun _=>True)) := by ring
      _ ≤ (1-logistic b)*weightedEvent E (fun u => ∀ j∈I,u j=v j) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (logistic_lt_one b).le)
      _ ≤ _ := h
end GibbsFit.Binary
