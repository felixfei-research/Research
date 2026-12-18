import EndoChainAttach
noncomputable section
namespace EndoJordan
open Set

def chainTile (x a b : ℕ→ℝ) (i : ℕ) : Set Plane := Icc (x i) (x (i+1)) ×ˢ Icc (a i) (b i)
def chainPrefix (x a b : ℕ→ℝ) (n : ℕ) : Set Plane := ⋃ i : Fin n, chainTile x a b i.val

theorem chainPrefix_succ (x a b : ℕ→ℝ) (n : ℕ) :
    chainPrefix x a b (n+1) = chainPrefix x a b n ∪ chainTile x a b n := by
  ext p
  simp only [chainPrefix,mem_iUnion,mem_union]
  constructor
  · rintro ⟨i,h⟩
    by_cases e : i.val=n
    · exact Or.inr (e ▸ h)
    · have H : i.val<n := by have := i.isLt; omega
      exact Or.inl ⟨⟨i.val,H⟩,h⟩
  · rintro (⟨i,h⟩|h)
    · exact ⟨⟨i.val,i.isLt.trans (Nat.lt_succ_self n)⟩,h⟩
    · exact ⟨⟨n,Nat.lt_succ_self n⟩,h⟩

theorem chainPrefix_closed (x a b : ℕ→ℝ) (n : ℕ) : IsClosed (chainPrefix x a b n) :=
  isClosed_iUnion_of_finite (fun _ => isClosed_Icc.prod isClosed_Icc)

theorem chainPrefix_le (x a b : ℕ→ℝ) (hx : Monotone x) (n : ℕ) :
    chainPrefix x a b n ⊆ Iic (x n) ×ˢ (univ:Set ℝ) := by
  intro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  exact ⟨hi.1.2.trans (hx (Nat.succ_le_of_lt i.isLt)),mem_univ _⟩

theorem chainTile_eq_rect (x a b : ℕ→ℝ) (n : ℕ) :
    chainTile x a b n = rect (x n) (a n) (x (n+1)-x n) (b n-a n) := by
  unfold chainTile rect
  rw [add_sub_cancel,add_sub_cancel]

theorem chainPrefix_simple_loop (x a b : ℕ→ℝ) (hx : StrictMono x)
    (hY : ∀ i, a i<b i) (hNest : ∀ i,
      a i ≤ a (i+1) ∧ b (i+1)≤b i ∨ a (i+1)<a i ∧ b i<b (i+1)) (n : ℕ) :
    ∃ f, simpleLoop f ∧ f '' Icc 0 1=frontier (chainPrefix x a b (n+1)) ∧ f 0=(x 0,a 0) := by
  induction n with
  | zero =>
    rw [chainPrefix_succ,show chainPrefix x a b 0=∅ by simp [chainPrefix],empty_union,chainTile_eq_rect]
    exact rectangle_loop_at (sub_pos.mpr (hx (Nat.lt_succ_self 0))) (sub_pos.mpr (hY 0))
  | succ n ih =>
    obtain ⟨f,hf,hfR,h0⟩ := ih
    have hL : chainTile x a b n=leftTile (x (n+1)) (x (n+1)-x n) (a n) (b n) := by
      unfold chainTile leftTile
      rw [sub_sub_cancel]
    have hR : chainTile x a b (n+1)=rightTile (x (n+1)) (x (n+1+1)-x (n+1)) (a (n+1)) (b (n+1)) := by
      unfold chainTile rightTile
      rw [add_sub_cancel]
    rw [chainPrefix_succ,hL] at hfR
    obtain ⟨F,hF,hRange,hF0⟩ := chain_attach_one (sub_pos.mpr (hx (Nat.lt_succ_self n)))
      (sub_pos.mpr (hx (Nat.lt_succ_self (n+1)))) (hY n) (hY (n+1)) (hNest n)
      (by rw [sub_sub_cancel]; exact chainPrefix_le x a b hx.monotone n)
      (chainPrefix_closed x a b n) hf hfR (by rw [h0]; exact hx (Nat.zero_lt_succ _))
    refine ⟨F,hF,?_,hF0.trans h0⟩
    rwa [chainPrefix_succ,chainPrefix_succ,hL,hR]

#print axioms chainPrefix_simple_loop
end EndoJordan
