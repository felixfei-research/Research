import FringeOrbit

open scoped BigOperators ENNReal
namespace GWFringe

noncomputable def joinWord {m k : ℕ} (a : Fin m → ℕ) (b : Fin k → ℕ) :
    Fin (m+k) → ℕ := Fin.addCases a b

theorem wordWeight_join {m k : ℕ} (p : ℕ → ℝ≥0∞)
    (a : Fin m → ℕ) (b : Fin k → ℕ) :
    wordWeight p (joinWord a b) = wordWeight p a * wordWeight p b := by
  unfold wordWeight joinWord
  rw [Fin.prod_univ_add]
  simp

def leftWord {m k : ℕ} (x : Fin (m+k) → ℕ) : Fin m → ℕ := fun i => x (Fin.castAdd k i)
def rightWord {m k : ℕ} (x : Fin (m+k) → ℕ) : Fin k → ℕ := fun i => x (Fin.natAdd m i)

theorem weighted_fin_split {m k : ℕ} (p : ℕ → ℝ≥0∞)
    (A : (Fin m → ℕ) → ℝ≥0∞) (B : (Fin k → ℕ) → ℝ≥0∞) :
    weighted p (fun (x : Fin (m+k) → ℕ) => A (leftWord x) * B (rightWord x)) =
      weighted p A * weighted p B := by
  let E : (Fin m ⊕ Fin k → ℕ) ≃ (Fin (m+k) → ℕ) :=
    { toFun := fun x => x ∘ finSumFinEquiv.symm
      invFun := fun x => x ∘ finSumFinEquiv
      left_inv := by intro x; funext i; simp [Function.comp_def]
      right_inv := by intro x; funext i; simp [Function.comp_def] }
  unfold weighted
  rw [← E.tsum_eq]
  convert weighted_tsum_split p A B using 1
  congr 1
  funext x
  have hw : wordWeight p (E x) = wordWeight p x :=
    Equiv.prod_comp finSumFinEquiv.symm (fun i => p (x i))
  rw [hw]
  have hL : leftWord (E x) = x ∘ Sum.inl := by
    funext i
    change x (finSumFinEquiv.symm (Fin.castAdd k i)) = x (Sum.inl i)
    apply congrArg x
    apply finSumFinEquiv.injective
    simp [finSumFinEquiv]
  have hR : rightWord (E x) = x ∘ Sum.inr := by
    funext i
    change x (finSumFinEquiv.symm (Fin.natAdd m i)) = x (Sum.inr i)
    apply congrArg x
    apply finSumFinEquiv.injective
    simp [finSumFinEquiv]
  change wordWeight p x * (A (leftWord (E x)) * B (rightWord (E x))) = _
  rw [hL, hR]

#print axioms weighted_fin_split
end GWFringe
