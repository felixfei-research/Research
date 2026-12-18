import MZSampleWords

open scoped BigOperators
open MZCompletion
namespace MZSample

theorem row_le_one {A : Type*} [Fintype A] (Q : A → ℝ)
    (hn : ∀ a,0≤Q a) (hs : ∑ a,Q a=1) (a : A) : Q a ≤ 1 := by
  classical
  rw [←hs]
  exact Finset.single_le_sum (f:=Q) (fun a _ => hn a) (Finset.mem_univ a)

theorem mismatch_controls_indicator {A : Type*} [Fintype A] [DecidableEq A]
    (Q : A → ℝ) (hn : ∀ a,0≤Q a) (hs : ∑ a,Q a=1) (x a : A) :
    |Q a-indicator x a| ≤ 1-Q x := by
  by_cases H : x=a
  · subst a
    rw [indicator,if_pos rfl,abs_of_nonpos (sub_nonpos.mpr (row_le_one Q hn hs x))]
    ring_nf
    exact le_rfl
  · have hle : Q a+Q x ≤ 1 := by
      rw [←hs]
      have h := Finset.sum_le_sum_of_subset_of_nonneg
        (f:=Q) (Finset.subset_univ ({a,x} : Finset A)) (fun b _ _ => hn b)
      simpa [Ne.symm H] using h
    simp only [indicator,if_neg H,sub_zero,abs_of_nonneg (hn a)]
    linarith

theorem pair_correction_bound {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : A → ℝ) (hP0 : ∀ a,0≤P a) (hQ0 : ∀ a,0≤Q a)
    (hP : ∑ a,P a=1) (hQ : ∑ a,Q a=1) (x y a b : A) :
    |P a*Q b-indicator x a*indicator y b| ≤ (1-P x)+(1-Q y) := by
  have hI : 0 ≤ indicator x a := by unfold indicator; split <;> norm_num
  have hi : indicator x a≤1 := by unfold indicator; split <;> norm_num
  rw [show P a*Q b-indicator x a*indicator y b =
      (P a-indicator x a)*Q b+indicator x a*(Q b-indicator y b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (hQ0 b),abs_of_nonneg hI]
  have h1 := (mul_le_mul_of_nonneg_left (row_le_one Q hQ0 hQ b)
    (abs_nonneg (P a-indicator x a))).trans_eq (mul_one _)
  have h2 := (mul_le_mul_of_nonneg_right hi (abs_nonneg (Q b-indicator y b))).trans_eq (one_mul _)
  exact add_le_add (h1.trans (mismatch_controls_indicator P hP0 hP x a))
    (h2.trans (mismatch_controls_indicator Q hQ0 hQ y b))

noncomputable def correctedPair {n d B : ℕ} (π : Fin (d+1) → ℝ)
    (samples : Fin B → Word n d) (k : Fin n) (a b : Fin (d+1)) : ℝ :=
  (∑ w : Fin B, ∑ i : Fin (n-k.val),
    corrected π samples w (lowPos k i) a * corrected π samples w (highPos k i) b) /
  ((B:ℝ)*((n-k.val:ℕ):ℝ))

theorem correctedPair_bound {n d B : ℕ} (hB : 0<B) (π : Fin (d+1) → ℝ)
    (hπ : ∑ a,π a=1) (hπ0 : ∀ a,0≤π a) (samples : Fin B → Word n d) {e : ℝ}
    (hm : ∀ i a, |marginal samples i a-π a|≤e) (k : Fin n) (a b : Fin (d+1)) :
    |correctedPair π samples k a b-empirical B (observeWord (.inr (k,a,b))) samples| ≤ (d+1:ℝ)*e := by
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  have hK : (0:ℝ)<((n-k.val:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt k.isLt
  have hden := mul_pos hB' hK
  let M (i : Fin (n+1)) (w : Fin B) := 1 - corrected π samples w i (samples w i)
  have hM (i : Fin (n+1)) : (∑ w,M i w)/B ≤ (d+1:ℝ)*e/2 := by
    rw [show (∑ w,M i w)/B = (∑ a, |marginal samples i a-π a|)/2 from
      corrected_average_mismatch hB π hπ hπ0 samples i]
    gcongr
    calc
      _ ≤ ∑ _ : Fin (d+1),e := Finset.sum_le_sum fun a _ => hm i a
      _ = _ := by simp [nsmul_eq_mul]
  change |(∑ w : Fin B,∑ i : Fin (n-k.val),_) / _ -
    (∑ w : Fin B,(∑ i : Fin (n-k.val),_) / ((n-k.val:ℕ):ℝ))/B| ≤ _
  rw [←Finset.sum_div,div_div,mul_comm ((n-k.val:ℕ):ℝ) (B:ℝ),←sub_div,
    abs_div,abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hp (w : Fin B) :
      |(∑ i : Fin (n-k.val),corrected π samples w (lowPos k i) a*corrected π samples w (highPos k i) b) -
       ∑ i : Fin (n-k.val),indicator (samples w (lowPos k i)) a*indicator (samples w (highPos k i)) b| ≤
        ∑ i : Fin (n-k.val),(M (lowPos k i) w+M (highPos k i) w) := by
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact pair_correction_bound _ _ (corrected_nonnegative hB π hπ0 samples w _) 
      (corrected_nonnegative hB π hπ0 samples w _)
      (corrected_row hB π hπ samples w _) (corrected_row hB π hπ samples w _) _ _ _ _
  refine (Finset.sum_le_sum fun w _ => hp w).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin (n-k.val), (d+1:ℝ)*e*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_add_distrib]
      have h₁ := (div_le_iff₀ hB').mp (hM (lowPos k i))
      have h₂ := (div_le_iff₀ hB').mp (hM (highPos k i))
      linarith
    _ = _ := by simp [nsmul_eq_mul]; ring

end MZSample
