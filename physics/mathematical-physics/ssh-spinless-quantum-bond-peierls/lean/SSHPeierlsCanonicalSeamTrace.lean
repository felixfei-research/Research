import SSHPeierlsCanonicalTaylorFolding
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped BigOperators

namespace SSHPeierls

section Charge
variable {β : Type*} [Fintype β] [DecidableEq β]

theorem electronCount_as_sum (s : β → Bool) :
    electronCount s = ∑ i, if s i = true then (1 : ℕ) else 0 :=
  (Finset.sum_boole (fun i => s i = true) Finset.univ).symm

theorem electronCount_le (s : β → Bool) : electronCount s ≤ Fintype.card β :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- Geometric reflection with an occupation flip, before entrywise complex conjugation. -/
def holeMap (e : β ≃ β) (s : β → Bool) : β → Bool := fun i => !(s (e i))

theorem holeMap_inverse (e : β ≃ β) (s : β → Bool) :
    holeMap e.symm (holeMap e s) = s := by
  funext i
  simp [holeMap]

theorem electronCount_hole (e : β ≃ β) (s : β → Bool) :
    electronCount s + electronCount (holeMap e s) = Fintype.card β := by
  simp only [electronCount_as_sum, holeMap]
  rw [e.sum_comp (fun i : β => if (!s i) = true then (1 : ℕ) else 0)]
  rw [← Finset.sum_add_distrib]
  have h (i : β) : (if s i = true then (1 : ℕ) else 0) +
      (if (!s i) = true then 1 else 0) = 1 := by
    cases hi : s i <;> simp [hi]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] <;> rfl

abbrev HalfFilledPair (β : Type*) [Fintype β] :=
  {p : (β → Bool) × (β → Bool) //
    electronCount p.1 + electronCount p.2 = Fintype.card β}

abbrev PairChargeFiber (β : Type*) [Fintype β] :=
  Σ q : Fin (Fintype.card β + 1), Canonical β q.val × Canonical β q.val

private def matchCharge (e : β ≃ β) (p : HalfFilledPair β) : PairChargeFiber β := by
  refine ⟨⟨electronCount p.1.1, Nat.lt_succ_of_le (electronCount_le p.1.1)⟩,
    ⟨⟨p.1.1, rfl⟩, ⟨holeMap e p.1.2, ?_⟩⟩⟩
  have hp := p.property
  have hh := electronCount_hole e p.1.2
  change electronCount (holeMap e p.1.2) = electronCount p.1.1
  omega

private def unmatchCharge (e : β ≃ β) (p : PairChargeFiber β) : HalfFilledPair β := by
  refine ⟨(p.2.1.1, holeMap e.symm p.2.2.1), ?_⟩
  change electronCount p.2.1.1 + electronCount (holeMap e.symm p.2.2.1) = Fintype.card β
  have h : electronCount p.2.1.1 = electronCount p.2.2.1 := p.2.1.property.trans p.2.2.property.symm
  rw [h]
  exact electronCount_hole e.symm p.2.2.1

def pairChart (e : β ≃ β) : HalfFilledPair β ≃ PairChargeFiber β where
  toFun := matchCharge e
  invFun := unmatchCharge e
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (holeMap_inverse e p.1.2)
  right_inv p := by
    rcases p with ⟨⟨q, hq⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
    change electronCount u = q at hu
    subst q
    apply Sigma.ext
    · apply Fin.ext
      rfl
    apply heq_of_eq
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      exact (by simpa only [Equiv.symm_symm] using holeMap_inverse e.symm v)

def halfTheta (e : β ≃ β) (V : Matrix (β → Bool) (β → Bool) ℂ) :
    Matrix (β → Bool) (β → Bool) ℂ :=
  fun s t => star (V (holeMap e s) (holeMap e t))

def tensorEntries {γ : Type*} (U : Matrix γ γ ℂ) (V : Matrix γ γ ℂ) :
    Matrix (γ × γ) (γ × γ) ℂ := fun p q => U p.1 q.1 * V p.2 q.2

def canonicalPairTrace (e : β ≃ β) (U V : Matrix (β → Bool) (β → Bool) ℂ) : ℂ :=
  Matrix.trace (fun p q : HalfFilledPair β => tensorEntries U (halfTheta e V) p.1 q.1)

def sectorTrace (q : ℕ) (U : Matrix (β → Bool) (β → Bool) ℂ) : ℂ :=
  Matrix.trace (fun s t : Canonical β q => U s.1 t.1)

/-- Original canonical spatial trace identity. Neither half-word is assumed to preserve charge. -/
theorem canonicalPairTrace_eq (e : β ≃ β) (U V : Matrix (β → Bool) (β → Bool) ℂ) :
    canonicalPairTrace e U V =
      ∑ q : Fin (Fintype.card β + 1), sectorTrace q.val U * star (sectorTrace q.val V) := by
  change (∑ p : HalfFilledPair β, U p.1.1 p.1.1 *
      star (V (holeMap e p.1.2) (holeMap e p.1.2))) = _
  calc
    _ = ∑ p : PairChargeFiber β, U p.2.1.1 p.2.1.1 * star (V p.2.2.1 p.2.2.1) := by
      exact Fintype.sum_equiv (pairChart e) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro q _
      unfold sectorTrace Matrix.trace
      rw [star_sum, Fintype.sum_mul_sum]
      exact Fintype.sum_prod_type _

theorem canonicalPairTrace_self_re (e : β ≃ β) (U : Matrix (β → Bool) (β → Bool) ℂ) :
    (canonicalPairTrace e U U).re =
      ∑ q : Fin (Fintype.card β + 1), ‖sectorTrace q.val U‖ ^ 2 := by
  rw [canonicalPairTrace_eq]
  change Complex.reCLM (∑ q : Fin (Fintype.card β + 1),
      sectorTrace q.val U * star (sectorTrace q.val U)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  let z := sectorTrace q.val U
  change (z * starRingEnd ℂ z).re = ‖z‖^2
  rw [Complex.mul_conj']
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

end Charge

def splitSite (k : ℕ) : Fin (2*k+1) ⊕ Fin (2*k+1) ≃ Fin (4*k+2) :=
  finSumFinEquiv.trans (Equiv.cast (congrArg Fin (by omega : (2*k+1)+(2*k+1) = 4*k+2)))

def splitSpins (k : ℕ) (s : Fin (4*k+2) → Bool) :
    (Fin (2*k+1) → Bool) × (Fin (2*k+1) → Bool) :=
  (fun i => s (splitSite k (.inl i)), fun i => s (splitSite k (.inr i)))

def glueSpins (k : ℕ) (p : (Fin (2*k+1) → Bool) × (Fin (2*k+1) → Bool)) :
    Fin (4*k+2) → Bool := fun i => Sum.elim p.1 p.2 ((splitSite k).symm i)

theorem glue_splitSpins (k : ℕ) (s : Fin (4*k+2) → Bool) :
    glueSpins k (splitSpins k s) = s := by
  funext i
  unfold glueSpins splitSpins
  cases hi : (splitSite k).symm i with
  | inl j =>
      have h := (splitSite k).apply_symm_apply i
      rw [hi] at h
      simpa only [hi] using congrArg s h
  | inr j =>
      have h := (splitSite k).apply_symm_apply i
      rw [hi] at h
      simpa only [hi] using congrArg s h

theorem split_glueSpins (k : ℕ) (p : (Fin (2*k+1) → Bool) × (Fin (2*k+1) → Bool)) :
    splitSpins k (glueSpins k p) = p := by
  apply Prod.ext <;> funext i <;> simp [splitSpins, glueSpins]

theorem splitSpins_count (k : ℕ) (s : Fin (4*k+2) → Bool) :
    electronCount (splitSpins k s).1 + electronCount (splitSpins k s).2 = electronCount s := by
  simp only [electronCount_as_sum, splitSpins]
  rw [← (splitSite k).sum_comp (fun i => if s i = true then (1 : ℕ) else 0)]
  rw [Fintype.sum_sum_type]

/-- Identify the exact original 4k+2 half-filled sector with the two canonical halves. -/
def sshHalfFilledChart (k : ℕ) : SSHBasis k ≃ HalfFilledPair (Fin (2*k+1)) where
  toFun s := ⟨splitSpins k s.1, by rw [splitSpins_count, s.property, Fintype.card_fin]⟩
  invFun p := ⟨glueSpins k p.1, by
    have h := splitSpins_count k (glueSpins k p.1)
    rw [split_glueSpins] at h
    rw [← h]
    simpa only [Fintype.card_fin] using p.property⟩
  left_inv s := Subtype.ext (glue_splitSpins k s.1)
  right_inv p := Subtype.ext (split_glueSpins k p.1)

def sshCanonicalReflected (k : ℕ) (e : Fin (2*k+1) ≃ Fin (2*k+1))
    (U V : Matrix (Fin (2*k+1) → Bool) (Fin (2*k+1) → Bool) ℂ) :
    Matrix (SSHBasis k) (SSHBasis k) ℂ :=
  fun s t => tensorEntries U (halfTheta e V) ((sshHalfFilledChart k s).1) ((sshHalfFilledChart k t).1)

theorem sshCanonicalTrace_chargeGram (k : ℕ) (e : Fin (2*k+1) ≃ Fin (2*k+1))
    (U V : Matrix (Fin (2*k+1) → Bool) (Fin (2*k+1) → Bool) ℂ) :
    Matrix.trace (sshCanonicalReflected k e U V) =
      ∑ q : Fin (Fintype.card (Fin (2*k+1)) + 1), sectorTrace q.val U * star (sectorTrace q.val V) := by
  calc
    Matrix.trace (sshCanonicalReflected k e U V) = canonicalPairTrace e U V :=
      (sshHalfFilledChart k).sum_comp (fun p => tensorEntries U (halfTheta e V) p.1 p.1)
    _ = _ := canonicalPairTrace_eq e U V

end SSHPeierls
