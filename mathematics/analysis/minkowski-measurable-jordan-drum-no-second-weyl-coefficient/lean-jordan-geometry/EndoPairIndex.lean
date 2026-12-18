import EndoRoomDisjoint
import EndoTubeNormalization
noncomputable section
namespace EndoJordan
open EndoSpray

theorem blockEdge_rows (q n : ℕ) :
    blockEdge (2*q) (n+1) = blockEdge (2*q) n + rows q n ^ 2 := by
  rw [blockEdge_succ, rows, ← pow_mul]
  rw [Nat.mul_comm]

def blockPairCount (q n : ℕ) := rows q n ^ 2
abbrev PairId (q : ℕ) := Σ n, Fin (blockPairCount q n)

theorem blockIndex_of_le_lt {p n j : ℕ} (h₁ : blockEdge p n ≤ j)
    (h₂ : j < blockEdge p (n+1)) : blockIndex p j = n+1 := by
  have hle : blockIndex p j ≤ n+1 :=
    Nat.find_min' (blockExists p j) (Nat.succ_le_of_lt h₂)
  apply le_antisymm hle
  by_contra! h
  have H := (blockEdge_mono p) (show blockIndex p j ≤ n by omega)
  have H' := blockTop_ge p j
  unfold blockTop at H'
  omega

def pairIndex (q : ℕ) : PairId q ≃ ℕ := by
  let p := 2*q
  let f : PairId q → ℕ := fun x => blockEdge p x.1+x.2.val
  have hb (j : ℕ) :
      blockEdge p (blockIndex p j-1) ≤ j ∧
        j < blockEdge p (blockIndex p j-1)+blockPairCount q (blockIndex p j-1) := by
    have hprev := blockPrev_lt p j
    have htop := blockTop_ge p j
    unfold blockTop at htop
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (blockIndex_pos p j).ne'
    rw [hn,Nat.succ_sub_one] at hprev ⊢
    rw [hn,Nat.succ_eq_add_one,blockEdge_rows] at htop
    subst p
    unfold blockPairCount
    omega
  let g : ℕ → PairId q := fun j =>
    ⟨blockIndex p j-1,⟨j-blockEdge p (blockIndex p j-1),by have := hb j; omega⟩⟩
  refine ⟨f,g,?_,?_⟩
  · rintro ⟨n,i⟩
    dsimp [f,g]
    have H : blockIndex p (blockEdge p n+i.val) = n+1 := by
      apply blockIndex_of_le_lt (Nat.le_add_right ..)
      rw [show p=2*q from rfl,blockEdge_rows]
      simpa [blockPairCount] using i.isLt
    apply Sigma.ext (by simp [H])
    apply (Fin.heq_ext_iff ?_).mpr
    · simp [H]
    · simp [H]
  · intro j
    have H := (hb j).1
    dsimp [f,g]
    omega

theorem paperScale_pairIndex (D : ℝ) (q : ℕ) (i : PairId q) :
    paperScale D (2*q) (pairIndex q i) = radius D q i.1 := by
  rcases i with ⟨n,i⟩
  have hn : blockIndex (2*q) (blockEdge (2*q) n+i.val)=n+1 := by
    apply blockIndex_of_le_lt (Nat.le_add_right ..)
    rw [blockEdge_rows]
    simpa [blockPairCount] using i.isLt
  unfold paperScale radius blockTop
  change (blockEdge (2*q) (blockIndex (2*q) (blockEdge (2*q) n+i.val)) : ℝ)^(-1/D) = _
  rw [hn]

#print axioms paperScale_pairIndex
end EndoJordan
