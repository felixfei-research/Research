import MZCTMC

open scoped BigOperators Matrix Matrix.Norms.Operator
namespace MZCompletion

theorem readout_marginal {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (hm : ∀ i a, massAt word p i a=π a) (f : Fin (d+1) → ℝ) :
    expectation (n+1) p (fun s => f (word s.1 s.2)) =
      ∑ a, π a*f a := by
  rw [expectation,Fintype.sum_prod_type,Finset.sum_comm]
  unfold phi
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  have he (i : Fin (n+1)) :
      (∑ w, p w*f (word w i)) = ∑ a,π a*f a := by
    rw [mean_as_mass]
    simp only [hm]
  simp_rw [he]
  have hn : ((n+1 : ℕ):ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul]
  field_simp

theorem generator_off_diag {W : Type} [Fintype W] [DecidableEq W]
    (N : ℕ) (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (h : ℝ) (hh : 0<h)
    (i j : Hidden W N) (hne : i≠j) :
    0 ≤ rate (tick N p) h i j := by
  rw [rate,Matrix.smul_apply,Matrix.sub_apply, Matrix.one_apply_ne hne,sub_zero,smul_eq_mul]
  exact mul_nonneg (by positivity) (tick_nonneg N hp _ _)

theorem generator_rows {W : Type} [Fintype W] [DecidableEq W]
    (N : ℕ) (p : W → ℝ) (hp : ∑ w,p w=1) (h : ℝ) (i : Hidden W N) :
    ∑ j, rate (tick N p) h i j = 0 := by
  simp only [rate,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,← Finset.mul_sum,
    Finset.sum_sub_distrib, tick_row_one N hp]
  simp [Matrix.one_apply]

/-- The positive-completion endpoint of Theorem 6, in centered test-function form.
The actual finite sampled-word law is q; its common one-position marginal is π.
Input lag forms are computed from q, not supplied independently. -/
theorem finite_positive_completion {n d : ℕ}
    (q : Word n d → ℝ) (π : Fin (d+1) → ℝ) (h : ℝ)
    (hn : 1≤n) (hh : 0<h) (hq : ∀ w,0≤q w) (hqsum : ∑ w,q w=1)
    (hπ : ∑ a,π a=1) (hm : ∀ i a, massAt id q i a=π a) :
    ∃ (W : Type) (hfint : Fintype W) (hdec : DecidableEq W) (word : W → Word n d) (p : W → ℝ),
      letI : Fintype W := hfint
      letI : DecidableEq W := hdec
      (∀ w,0<p w) ∧ (∑ w,p w=1) ∧
      Fintype.card (Hidden W (n+1)) ≤ (n+1)*(1+(n+1)*d+n*d^2) ∧
      (∀ f : Fin (d+1) → ℝ, expectation (n+1) p (fun s => f (word s.1 s.2)) = ∑ a,π a*f a) ∧
      (∀ i j, i≠j → 0≤rate (tick (n+1) p) h i j) ∧
      (∀ i, ∑ j,rate (tick (n+1) p) h i j=0) ∧
      Continuous (transition (tick (n+1) p) h) ∧
      transition (tick (n+1) p) h 0 = 1 ∧
      (∀ s t, transition (tick (n+1) p) h (s+t) =
        transition (tick (n+1) p) h s * transition (tick (n+1) p) h t) ∧
      (∀ t i, ∑ j,transition (tick (n+1) p) h t i j=1) ∧
      (∀ t, 0≤t → ∀ i j, 0≤transition (tick (n+1) p) h t i j) ∧
      (∀ t, 0<t → ∀ i j, 0<transition (tick (n+1) p) h t i j) ∧
      (∀ (t : ℝ) (F : Hidden W (n+1) → ℝ), expectation (n+1) p (transition (tick (n+1) p) h t *ᵥ F) = expectation (n+1) p F) ∧
      (∀ f g, Centered π f → Centered π g → ∀ t,
        HasSum (fun k => poissonWeight (t/h) k *
          (if k<n+1 then (1-(k:ℝ)/(n+1:ℝ))*finiteInputLag q π f g k else 0))
          (readoutCorr word p (transition (tick (n+1) p) h t) f g)) := by
  classical
  obtain ⟨W,hW,word,p,hbound,hp,hpsum,hfeat⟩ := compressed q π hq hqsum
  letI : Fintype W := hW
  letI : DecidableEq W := Classical.decEq W
  have hmarg := original_marginals word p q π hpsum hqsum hm hfeat
  refine ⟨W,hW,inferInstance,word,p,hp,hpsum,?_,readout_marginal word p π hmarg,
    generator_off_diag _ p (fun w => (hp w).le) h hh,
    generator_rows _ p hpsum h,transition_continuous _ h,transition_zero _ h,transition_add _ h,
    ctmc_row_sum _ p hpsum h,fun t ht => ctmc_nonnegative _ p (fun w => (hp w).le) hh ht,
    fun t ht => ctmc_strict _ p hp hh ht,ctmc_stationary _ p hpsum h,?_⟩
  · simp only [Hidden,Fintype.card_prod,Fintype.card_fin]
    rw [mul_comm (Fintype.card W)]
    exact Nat.mul_le_mul_left _ hbound
  · intro f g hf hg t
    exact readoutCorr_poisson word p q π f g hπ hf hg hmarg hfeat h t

end MZCompletion
#print axioms MZCompletion.finite_positive_completion
