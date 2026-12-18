import GibbsJensen
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
noncomputable def wholeWordPenalty (b : Block k) : ℝ := by
  classical
  exact if ∀ j, b j = true then ((k+1 : ℕ):ℝ)⁻¹ else 0

def windowIndex {n : ℕ} (i : Fin (n+k+1)) (j : Fin (k+1)) : Fin (n+k+1) :=
  ⟨(i.val+j.val)%(n+k+1),Nat.mod_lt _ (by omega)⟩
theorem windowIndex_injective {n : ℕ} (i : Fin (n+k+1)) :
    Function.Injective (@windowIndex k n i) := by
  intro a b h
  let e : Fin (k+1) → Fin (n+k+1) := fun j => Fin.castLE (by omega) j
  have hh (j : Fin (k+1)) : windowIndex i j = i + e j := by
    apply Fin.ext
    simp [windowIndex,e,Fin.add_def]
  rw [hh,hh] at h
  have he : e a = e b := add_left_cancel h
  apply Fin.ext
  simpa [e] using congrArg (fun c : Fin (n+k+1) => c.val) he

theorem weighted_cyclic_word_penalty_le {n : ℕ} (f : Block k → ℝ) (b : ℝ)
    (hE : ∀ (i : Fin (n+k+1)) (u : Fin (n+k+1) → Bool), u i=true →
      cyclicEnergy f (flip i u)-cyclicEnergy f u ≤ b) :
    cycExpectation (cyclicEnergy f (n:=n)) (cyclicEnergy wholeWordPenalty (n:=n)) ≤
      ((n+k+1:ℕ):ℝ) * (logistic b)^(k+1) / ((k+1:ℕ):ℝ) := by
  classical
  let E := cyclicEnergy f (n:=n)
  let Z := ∑ u, Real.exp (-E u)
  have hZ : 0 < Z := cycZ_pos E
  have hk : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  let C := (((k+1:ℕ):ℝ)⁻¹)
  have hc : 0 ≤ C := inv_nonneg.mpr hk.le
  have hword (i : Fin (n+k+1)) :
      (∑ u, Real.exp (-E u) * wholeWordPenalty (cyclicWindow u i)) ≤
      C * ((logistic b)^(k+1) * Z) := by
    let I := Finset.univ.image (windowIndex i)
    have hI : I.card = k+1 := by
      simp [I, Finset.card_image_of_injective _ (windowIndex_injective i)]
    have hAll (u : Fin (n+k+1) → Bool) :
        (∀ j : Fin (k+1), cyclicWindow u i j=true) ↔ ∀ d∈I,u d=true := by
      constructor
      · intro h d hd
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
        exact h j
      · intro h j
        exact h _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    have h := finite_Gibbs_all_plus_bound E b hE I
    rw [hI] at h
    have heq : weightedEvent E (fun _ => True) = Z := by simp [weightedEvent,Z]
    rw [heq] at h
    have hsum :
      (∑ u, Real.exp (-E u) * wholeWordPenalty (cyclicWindow u i)) =
        C * weightedEvent E (fun u => ∀ j∈I,u j=true) := by
      unfold weightedEvent
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      unfold wholeWordPenalty
      rw [if_congr (hAll u) rfl rfl]
      by_cases h : ∀ j∈I,u j=true <;> simp [h,C,mul_comm]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left h hc
  have hsub :
      (∑ u, Real.exp (-E u) * cyclicEnergy wholeWordPenalty u) ≤
      ((n+k+1:ℕ):ℝ) * (C* ((logistic b)^(k+1) * Z)) := by
    unfold cyclicEnergy
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hword i)).trans_eq (by simp)
  change (∑ u, Real.exp (-E u) * cyclicEnergy wholeWordPenalty u)/Z ≤ _
  apply (div_le_iff₀ hZ).2
  convert hsub using 1
  dsimp [C]
  ring
end GibbsFit.Binary
