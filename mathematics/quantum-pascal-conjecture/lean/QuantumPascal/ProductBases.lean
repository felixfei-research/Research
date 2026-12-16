import QuantumPascal.Expansion
import QuantumPascal.Bases

/-! In a column the slope does not decrease in the product expansion, but the maximum
top index does: a column of positive lower index `k` and maximum top `k+y` gives
coefficient comparisons of maximum top `y`. A second application with zero top shift
then proves the rows. Thus neither one-step strong inequality is an independent input. -/

namespace QuantumPascal
open Parameters

variable {R : Type*} [CommRing R]

omit [CommRing R] in
private theorem reindex_lower (B : ℤ → ℤ → R)
    (symm : ∀ n k, B n k = B n (n-k)) {n k l : ℤ} (e : n-k=l) : B n k = B n l := by
  rw [symm n k, e]

/-- The column comparison directly in terms of top indices, including outer zero terms. -/
theorem columns_of_product_tops (B : ℤ → ℤ → R) (pos : R → Prop)
    (prod : ProductRule B) (zeroB : ∀ n k, k < 0 ∨ n < k → B n k = 0)
    (symm : ∀ n k, B n k = B n (n-k)) (unitB : ∀ n : ℤ, 0 ≤ n → B n 0 = 1)
    (hB : ∀ n k, pos (B n k)) (hzero : pos 0)
    (hmul : ∀ {p q}, pos p → pos q → pos (p*q))
    (hsum : ∀ (s : Finset ℤ) (f : ℤ → R), (∀ i ∈ s, pos (f i)) → pos (∑ i ∈ s, f i))
    (k p q : ℤ) (hk : 0 ≤ k) (hpq : p+2 ≤ q) :
    pos (B (p+1) k * B (q-1) k - B p k * B q k) := by
  suffices bound : ∀ N : ℕ, ∀ k p q : ℤ, 0 ≤ k → p+2 ≤ q → q ≤ (N:ℤ) →
      pos (B (p+1) k * B (q-1) k - B p k * B q k) from
    bound q.toNat k p q hk hpq (Int.self_le_toNat q)
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro k p q hk hpq hN
    by_cases hp : p < k
    · rw [zeroB p k (Or.inr hp), zero_mul, sub_zero]
      exact hmul (hB _ _) (hB _ _)
    by_cases hk0 : k = 0
    · subst k
      rw [unitB _ (by omega), unitB _ (by omega), unitB _ (by omega), unitB _ (by omega),
          sub_self]
      exact hzero
    let b := q-k
    let L := q-p
    have hb : 0 ≤ b := by dsimp [b]; omega
    have hL : 2 ≤ L := by dsimp [L]; omega
    have hLb : L ≤ b := by dsimp [L,b]; omega
    have small : b.toNat < N := by omega
    have e := aligned_expansion B prod zeroB k b 1 0 L hk (by decide) (by decide) hL (by simpa)
    have ent (t : ℤ) : compEntry B k b 1 0 t = B (q-t) k := by
      unfold compEntry
      rw [symm _ (b - t * (1 + 0))]
      dsimp only [b]
      congr 1 <;> ring
    simp only [ent, sub_zero, show q-(L-1) = p+1 by dsimp [L]; ring,
      show q-L = p by dsimp [L]; ring] at e
    rw [mul_comm (B (p+1) k), mul_comm (B p k), e]
    apply hsum
    intro r hr
    apply hmul _ (hB _ _)
    have hrle : r ≤ b-1 := by
      have h := (Finset.mem_Icc.mp hr).2
      simpa [Q] using h
    let c := b-r-1
    have hc : 0 ≤ c := by dsimp [c]; omega
    have smaller := ih b.toNat small c (b-L) b hc (by omega) (Int.self_le_toNat b)
    have eq : coeff B b 1 0 L r =
        B ((b-L)+1) c * B (b-1) c - B (b-L) c * B b c := by
      unfold coeff P Q delta
      simp only [sub_zero, zero_mul, one_mul]
      have flip (n i : ℤ) (h : n-i = c) := reindex_lower B symm h
      congr 1 <;> congr 1 <;> (first
        | apply flip; dsimp [c]; ring
        | rw [symm _ _]; congr 1 <;> dsimp [c] <;> ring)
    rwa [eq]

theorem columns_of_product (B : ℤ → ℤ → R) (pos : R → Prop)
    (prod : ProductRule B) (zeroB : ∀ n k, k < 0 ∨ n < k → B n k = 0)
    (symm : ∀ n k, B n k = B n (n-k)) (unitB : ∀ n : ℤ, 0 ≤ n → B n 0 = 1)
    (hB : ∀ n k, pos (B n k)) (hzero : pos 0)
    (hmul : ∀ {p q}, pos p → pos q → pos (p*q))
    (hsum : ∀ (s : Finset ℤ) (f : ℤ → R), (∀ i ∈ s, pos (f i)) → pos (∑ i ∈ s, f i)) :
    Columns B pos := by
  intro k x y hk hx hxy
  have h := columns_of_product_tops B pos prod zeroB symm unitB hB hzero @hmul hsum k
    (k+x) (k+y) hk (by omega)
  convert h using 1; ring_nf

theorem rows_of_product (B : ℤ → ℤ → R) (pos : R → Prop)
    (prod : ProductRule B) (zeroB : ∀ n k, k < 0 ∨ n < k → B n k = 0)
    (symm : ∀ n k, B n k = B n (n-k)) (unitB : ∀ n : ℤ, 0 ≤ n → B n 0 = 1)
    (hB : ∀ n k, pos (B n k)) (hzero : pos 0)
    (hmul : ∀ {p q}, pos p → pos q → pos (p*q))
    (hsum : ∀ (s : Finset ℤ) (f : ℤ → R), (∀ i ∈ s, pos (f i)) → pos (∑ i ∈ s, f i)) :
    Rows B pos := by
  intro n x y hx hxy hyn
  let b := n-x
  let L := y-x
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hb : L ≤ b := by dsimp [L,b]; omega
  have e := aligned_expansion B prod zeroB x b 0 1 L hx (by decide) (by decide) hL (by simpa)
  have ent (t : ℤ) : compEntry B x b 0 1 t = B n (x+t) := by
    unfold compEntry
    rw [symm _ (b - t * (0 + 1))]
    dsimp only [b]
    congr 1 <;> ring
  simp only [ent, add_zero, show x+(L-1) = y-1 by dsimp [L]; ring,
      show x+L = y by dsimp [L]; ring] at e
  rw [e]
  apply hsum
  intro r hr
  apply hmul _ (hB _ _)
  have smaller := columns_of_product_tops B pos prod zeroB symm unitB hB hzero @hmul hsum
    r (b-L) b (Finset.mem_Icc.mp hr).1 (by omega)
  have eq : coeff B b 0 1 L r =
      B (b-1) r * B ((b-L)+1) r - B b r * B (b-L) r := by
    unfold coeff P Q delta
    simp only [zero_mul, one_mul, sub_zero, add_zero]
    congr 1 <;> congr 1 <;> congr 1 <;> ring
  rwa [eq, mul_comm (B (b-1) r), mul_comm (B b r)]

end QuantumPascal
