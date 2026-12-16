import QuantumPascal.PfaffFactors
import QuantumPascal.Expansion

/-! A direct Laurent-polynomial proof of the specialized centered quantum
Pfaff–Saalschütz rule. All sums and cancellations are finite or integral. -/

namespace QuantumPascal
open LaurentPolynomial

private theorem sine_interp (A B C : ℤ) :
    sine A * sine (B-C) = sine (A-C) * sine B + sine (B-A) * sine C := by
  simp only [sine, mul_sub, sub_mul, ← T_add]
  ring_nf

private theorem sine_coefficient (n j c : ℤ) :
    sine (n+1)*sine (n+c+1) =
      sine (j+c)*sine j + sine (n+j+c+1)*sine (n+1-j) := by
  simp only [sine, mul_sub, sub_mul, ← T_add]
  ring_nf

private theorem pfaff_slide (A n k : ℤ) (hn : 0 ≤ n) (hk : 0 ≤ k) :
    sine A * qbinom n k =
      sine (A-(n-k))*qbinom (n+1) (k+1) + sine (n+1-A)*qbinom n (k+1) := by
  apply mul_left_cancel₀ (sine_ne_zero (k+1) (by omega))
  have h := sine_interp A (n+1) (n-k)
  rw [show n+1-(n-k) = k+1 by ring] at h
  linear_combination qbinom n k * h -
    sine (A-(n-k)) * qbinom_up n k hn - sine (n+1-A) * qbinom_right n k hn

private theorem pfaff_raise (n j c : ℤ) (hn : 0 ≤ n) :
    sine (n+c+1)*qbinom (n+1) j =
      sine (j+c)*qbinom n (j-1) + sine (n+j+c+1)*qbinom n j := by
  apply mul_left_cancel₀ (sine_ne_zero (n+1) (by omega))
  have hu := qbinom_up n (j-1) hn
  rw [sub_add_cancel] at hu
  have hv := qbinom_up n (n-j) hn
  rw [show n-j+1 = n+1-j by ring, qbinom_complement (n+1) (n+1-j),
      sub_sub_cancel, qbinom_complement n (n-j), sub_sub_cancel] at hv
  linear_combination qbinom (n+1) j * sine_coefficient n j c +
    sine (j+c) * hu + sine (n+j+c+1) * hv

/-- Translate a finite interval by one. Both unmatched endpoints carry zero. -/
private theorem shift_weight (l u : ℤ) (f : ℤ → Laurent) (fl : f l = 0) (fu : f (u+1) = 0) :
    ∑ r ∈ Finset.Icc l u, f (r+1) = ∑ r ∈ Finset.Icc l u, f r := by
  calc
    _ = ∑ r ∈ Finset.Icc (l+1) (u+1), f r := by
      rw [← Finset.map_add_right_Icc, Finset.sum_map]
      rfl
    _ = ∑ r ∈ Finset.Icc l (u+1), f r := by
      apply Finset.sum_subset
      · intro r hr; simp only [Finset.mem_Icc] at *; omega
      · intro r hr hr'
        simp only [Finset.mem_Icc] at *
        rwa [show r = l by omega]
    _ = _ := by
      symm
      apply Finset.sum_subset
      · intro r hr; simp only [Finset.mem_Icc] at *; omega
      · intro r hr hr'
        simp only [Finset.mem_Icc] at *
        rwa [show r = u+1 by omega]

/-- The induction invariant for one fixed set of input parameters. -/
private def PfaffAt (h p s c : ℤ) : Prop :=
  qbinom (h+c) p * qbinom h s =
    ∑ r ∈ Finset.Icc c (s+c), qbinom (p-c) (r-c) * qbinom (s+c) r * qbinom (h+r) (p+s)

private theorem pfaff_base (h s c : ℤ) (hh : 0 ≤ h) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    PfaffAt h c s c := by
  dsimp only [PfaffAt]
  rw [Finset.sum_eq_single c]
  · simpa [qbinom, binomRect] using (qbinom_nested h s c hh hs hc)
  · intro r hr hne
    simp only [Finset.mem_Icc] at hr
    rw [qbinom_invalid (c-c) (r-c) (by omega), zero_mul, zero_mul]
  · intro hnc; simp [Finset.mem_Icc, hs] at hnc

private theorem pfaff_succ (h p s c : ℤ) (hh : 0 ≤ h) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hpc : c ≤ p) (ih : PfaffAt h p s c) : PfaffAt h (p+1) s c := by
  let n := p-c
  let u := s+c
  let k := p+s
  let A := h+c-p
  let D := fun r => qbinom n (r-c) * qbinom u r
  let W := fun r => qbinom (h+r) (k+1)
  let F := fun r => sine r * qbinom n (r-c-1) * qbinom u r * W r
  let G := fun r => sine (n+r+1) * D r * W r
  have hn : 0 ≤ n := by dsimp [n]; omega
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hk : 0 ≤ k := by dsimp [k]; omega
  have split_term (r : ℤ) (hr : r ∈ Finset.Icc c u) :
      sine A * (D r * qbinom (h+r) k) = F (r+1) + G r := by
    obtain ⟨hrc, _⟩ := Finset.mem_Icc.mp hr
    have slide := pfaff_slide A (h+r) k (by omega) hk
    rw [show A-(h+r-k) = u-r by dsimp [A,k,u]; ring,
        show h+r+1-A = n+r+1 by dsimp [A,n]; ring] at slide
    have wr := qbinom_right u r hu
    dsimp only [F,G,D,W]
    rw [show r+1-c-1 = r-c by ring, show h+(r+1) = h+r+1 by ring]
    linear_combination qbinom n (r-c) * qbinom u r * slide -
      qbinom n (r-c) * qbinom (h+r+1) (k+1) * wr
  have join_term (r : ℤ) : F r + G r =
      sine (p+1) * (qbinom (n+1) (r-c) * qbinom u r * W r) := by
    have raise := pfaff_raise n (r-c) c hn
    rw [show n+c+1 = p+1 by dsimp [n]; ring,
        show r-c+c = r by ring,
        show n+(r-c)+c+1 = n+r+1 by ring] at raise
    dsimp only [F,G,D]
    linear_combination -(qbinom u r * W r) * raise
  have f₀ : F c = 0 := by
    dsimp only [F]
    rw [qbinom_invalid n (c-c-1) (by omega)]; ring
  have f₁ : F (u+1) = 0 := by
    dsimp only [F]
    rw [qbinom_invalid u (u+1) (by omega)]; ring
  change qbinom (h+c) p * qbinom h s =
      ∑ r ∈ Finset.Icc c u, D r * qbinom (h+r) k at ih
  dsimp only [PfaffAt]
  rw [show p+1-c = n+1 by dsimp [n]; ring, show p+1+s = k+1 by dsimp [k]; ring]
  apply mul_left_cancel₀ (sine_ne_zero (p+1) (by omega))
  calc
    _ = sine A * (qbinom (h+c) p * qbinom h s) := by
      rw [← mul_assoc, qbinom_right (h+c) p (by omega), mul_assoc]
    _ = ∑ r ∈ Finset.Icc c u, (F (r+1) + G r) := by
      rw [ih, Finset.mul_sum]
      exact Finset.sum_congr rfl split_term
    _ = ∑ r ∈ Finset.Icc c u, (F r + G r) := by
      rw [Finset.sum_add_distrib, shift_weight c u F f₀ f₁, ← Finset.sum_add_distrib]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r _ => join_term r)

/-- The centered quantum Pfaff–Saalschütz identity in exactly the form needed
for the Euclidean descent. Induction on the excess `p-c` uses two Laurent
identities and the adjacent factorial ratios. -/
theorem qbinom_product_rule : ProductRule qbinom := by
  intro h p s c hh _ hs hc hpc
  let m := (p-c).toNat
  have hm : (m:ℤ) = p-c := Int.toNat_of_nonneg hpc
  have all_m (i : ℕ) : PfaffAt h (c+i) s c := by
    induction i with
    | zero => simpa using pfaff_base h s c hh hs hc
    | succ i ih =>
      simpa only [Nat.cast_succ, ← add_assoc] using pfaff_succ h (c+i) s c hh hs hc (by omega) ih
  have res := all_m m
  rwa [show c+(m:ℤ) = p by omega] at res

end QuantumPascal
