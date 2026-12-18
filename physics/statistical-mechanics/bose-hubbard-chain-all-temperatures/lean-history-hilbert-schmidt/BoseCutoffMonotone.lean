import BoseHistoryFactors

open scoped BigOperators Matrix
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 900000

def incl {Q R : ℕ} (h : Q ≤ R) (i : SiteConfig Q) : SiteConfig R :=
  ⟨i.val,by have := i.isLt; omega⟩

theorem incl_inj {Q R : ℕ} (h : Q ≤ R) : Function.Injective (incl h) :=
  fun _ _ e => Fin.ext (congrArg (fun z : SiteConfig R => z.val) e)

theorem factor_nonneg (Q : ℕ) (β U μ t : ℝ) (i j : SiteConfig Q) :
    0 ≤ factor Q β U μ t i j := by
  by_cases h : i = j
  · subst j; simp [factor,Real.exp_nonneg]
  · simp [factor,Matrix.diagonal_apply_ne _ h]

theorem ladder_nonneg (Q : ℕ) (up : Bool) (i j : SiteConfig Q) :
    0 ≤ ladder Q up i j := by
  cases up <;> simp only [ladder,Bool.false_eq_true, ↓reduceIte,annihilate,Matrix.transpose_apply,create] <;>
    split <;> positivity

theorem factor_incl {Q R : ℕ} (h : Q ≤ R) (β U μ t : ℝ) (i j : SiteConfig Q) :
    factor Q β U μ t i j = factor R β U μ t (incl h i) (incl h j) := by
  by_cases e : i = j
  · subst j; simp [factor,incl]
  · have e' : incl h i ≠ incl h j := fun hh => e (incl_inj h hh)
    simp [factor,Matrix.diagonal_apply_ne _ e,Matrix.diagonal_apply_ne _ e']

theorem ladder_incl {Q R : ℕ} (h : Q ≤ R) (up : Bool) (i j : SiteConfig Q) :
    ladder Q up i j = ladder R up (incl h i) (incl h j) := by
  cases up <;> rfl

def BlockLE {Q R : ℕ} (h : Q ≤ R) (A : Matrix (SiteConfig Q) (SiteConfig Q) ℝ)
    (B : Matrix (SiteConfig R) (SiteConfig R) ℝ) : Prop :=
  ∀ i j, A i j ≤ B (incl h i) (incl h j)

theorem mul_block_le {Q R : ℕ} (h : Q ≤ R)
    {A B : Matrix (SiteConfig Q) (SiteConfig Q) ℝ}
    {A' B' : Matrix (SiteConfig R) (SiteConfig R) ℝ}
    (hBn0 : ∀ i j, 0 ≤ B i j) (hBn : ∀ i j, 0 ≤ B' i j)
    (hA'n : ∀ i j, 0 ≤ A' i j) (hA : BlockLE h A A') (hB : BlockLE h B B') :
    BlockLE h (A*B) (A'*B') := by
  classical
  intro i j
  simp only [Matrix.mul_apply]
  refine (Finset.sum_le_sum (fun k _ => mul_le_mul (hA i k) (hB k j) ?_ (hA'n _ _))).trans ?_
  · exact hBn0 _ _
  · let e : SiteConfig Q ↪ SiteConfig R := ⟨incl h,incl_inj h⟩
    change (∑ k : SiteConfig Q, (fun l : SiteConfig R => A' (incl h i) l * B' l (incl h j)) (e k)) ≤ _
    let f (k : SiteConfig R) := A' (incl h i) k * B' k (incl h j)
    exact ((Finset.sum_map Finset.univ e f).symm.le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
        mul_nonneg (hA'n _ _) (hBn _ _))


theorem word_nonneg (Q : ℕ) (β U μ J t : ℝ) (es : List Event) (i j : SiteConfig Q) :
    0 ≤ word Q β U μ J t es i j := by
  induction es generalizing t i j with
  | nil => exact factor_nonneg .. 
  | cons e es ih =>
    simp only [word,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg
      (Finset.sum_nonneg fun l _ => mul_nonneg (ih _ _ _) (mul_nonneg (Real.sqrt_nonneg _) (ladder_nonneg ..)))
      (factor_nonneg ..)

theorem word_increasing {Q R : ℕ} (h : Q ≤ R) (β U μ J t : ℝ) (es : List Event) :
    BlockLE h (word Q β U μ J t es) (word R β U μ J t es) := by
  induction es generalizing t with
  | nil => exact fun i j => (factor_incl h β U μ (1-t) i j).le
  | cons e es ih =>
    simp only [word]
    apply mul_block_le h (fun i j => factor_nonneg ..) (fun i j => factor_nonneg ..)
    · intro i j
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (word_nonneg ..)
        (by simp only [Matrix.smul_apply,smul_eq_mul]; exact mul_nonneg (Real.sqrt_nonneg _) (ladder_nonneg ..))
    · apply mul_block_le h
      · intro i j; exact mul_nonneg (Real.sqrt_nonneg _) (ladder_nonneg ..)
      · intro i j; exact mul_nonneg (Real.sqrt_nonneg _) (ladder_nonneg ..)
      · exact word_nonneg R β U μ J e.time es
      · exact ih _
      · intro i j
        simp only [Matrix.smul_apply,smul_eq_mul,ladder_incl h e.up i j]
        exact le_rfl
    · exact fun i j => (factor_incl h β U μ (e.time-t) i j).le

theorem kernel_nonneg (Q : ℕ) (β U μ J : ℝ) (es : List Event) :
    0 ≤ pathKernel Q β U μ J es := by
  unfold pathKernel Matrix.trace
  exact Finset.sum_nonneg fun i _ => word_nonneg ..

theorem kernel_cutoff_monotone (β U μ J : ℝ) (es : List Event) :
    Monotone (fun Q => pathKernel Q β U μ J es) := by
  intro Q R h
  unfold pathKernel Matrix.trace
  let e : SiteConfig Q ↪ SiteConfig R := ⟨incl h,incl_inj h⟩
  refine (Finset.sum_le_sum (fun i _ => word_increasing h β U μ J 0 es i i)).trans ?_
  change (∑ i : SiteConfig Q, (fun k : SiteConfig R => word R β U μ J 0 es k k) (e i)) ≤ _
  let f (k : SiteConfig R) := word R β U μ J 0 es k k
  exact ((Finset.sum_map Finset.univ e f).symm.le).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => word_nonneg ..))

end BoseTransfer
