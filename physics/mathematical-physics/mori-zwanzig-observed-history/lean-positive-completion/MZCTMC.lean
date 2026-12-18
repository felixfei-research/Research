import MZLag

open scoped BigOperators Matrix Matrix.Norms.Operator
namespace MZCompletion

noncomputable def matrixPair {I : Type} [Fintype I]
    (u v : I → ℝ) (A : Matrix I I ℝ) : ℝ :=
  ∑ i, ∑ j, u i * A i j * v j

noncomputable def matrixPairAdd {I : Type} [Fintype I] (u v : I → ℝ) :
    Matrix I I ℝ →+ ℝ where
  toFun := matrixPair u v
  map_zero' := by simp [matrixPair]
  map_add' A B := by
    simp [matrixPair,mul_add,add_mul,Finset.sum_add_distrib]

theorem matrixPair_cont {I : Type} [Fintype I] (u v : I → ℝ) :
    Continuous (matrixPair u v) := by
  unfold matrixPair
  fun_prop

theorem matrixPair_smul {I : Type} [Fintype I] (u v : I → ℝ) (r : ℝ) (A : Matrix I I ℝ) :
    matrixPair u v (r • A) = r * matrixPair u v A := by
  simp only [matrixPair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matrixPair_poisson {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (h t : ℝ) (u v : I → ℝ) :
    HasSum (fun k => poissonWeight (t/h) k * matrixPair u v (S^k))
      (matrixPair u v (transition S h t)) := by
  have hs := (poissonized_matrix S h t).map (matrixPairAdd u v) (matrixPair_cont u v)
  change HasSum (fun k => matrixPair u v (poissonWeight (t/h) k • S^k))
    (matrixPair u v (transition S h t)) at hs
  simpa only [matrixPair_smul] using hs

theorem matrixPair_expectation {W : Type} [Fintype W] (N : ℕ) (p : W → ℝ)
    (g : Hidden W N → ℝ) (A : Matrix (Hidden W N) (Hidden W N) ℝ) :
    matrixPair (phi N p) g A = expectation N p (A *ᵥ g) := by
  simp only [matrixPair,expectation, Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem ctmc_stationary {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) (p : W → ℝ)
    (hs : ∑ w,p w=1) (h t : ℝ) (F : Hidden W N → ℝ) :
    expectation N p (transition (tick N p) h t *ᵥ F) = expectation N p F := by
  have he := matrixPair_poisson (tick N p) h t (phi N p) F
  simp only [matrixPair_expectation,tick_pow_expectation N p hs] at he
  have hh := (poisson_mass (t/h)).mul_right (expectation N p F)
  simpa using he.unique hh

theorem ctmc_row_sum {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) (p : W → ℝ)
    (hs : ∑ w,p w=1) (h t : ℝ) (s : Hidden W N) :
    ∑ j, transition (tick N p) h t s j = 1 := by
  classical
  let u : Hidden W N → ℝ := fun x => if x=s then 1 else 0
  let v : Hidden W N → ℝ := fun _ => 1
  have hue (A : Matrix (Hidden W N) (Hidden W N) ℝ) :
      matrixPair u v A = ∑ j, A s j := by
    simp [matrixPair,u,v,ite_mul,← Finset.ite_sum_zero]
  have hE := matrixPair_poisson (tick N p) h t u v
  simp only [hue,tick_pow_row_one N p hs,mul_one] at hE
  exact hE.unique (poisson_mass _)

theorem ctmc_nonnegative {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) (p : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) {h t : ℝ} (hh : 0<h) (ht : 0≤t) (a b : Hidden W N) :
    0 ≤ transition (tick N p) h t a b := by
  rw [← (transition_entry_hasSum (tick N p) h t a b).tsum_eq]
  exact tsum_nonneg fun k => mul_nonneg (by unfold poissonWeight; positivity)
    (tick_pow_nonneg N hp k a b)

theorem ctmc_strict {W : Type} [Fintype W] [DecidableEq W] (N : ℕ) (p : W → ℝ)
    (hp : ∀ w, 0 < p w) {h t : ℝ} (hh : 0<h) (ht : 0<t) (a b : Hidden W N) :
    0 < transition (tick N p) h t a b := by
  obtain ⟨k,hk⟩ := tick_irreducible N hp a b
  have he := transition_entry_hasSum (tick N p) h t a b
  rw [← he.tsum_eq]
  have hn (j : ℕ) : 0 ≤ poissonWeight (t/h) j * (tick N p ^ j) a b :=
    mul_nonneg (by unfold poissonWeight; positivity)
      (tick_pow_nonneg N (fun w => (hp w).le) j a b)
  have hs : 0 < poissonWeight (t/h) k * (tick N p ^ k) a b :=
    mul_pos (by unfold poissonWeight; positivity) hk
  exact he.summable.tsum_pos hn k hs

theorem readoutCorr_as_pair {W : Type} [Fintype W] {n d : ℕ} (word : W → Word n d)
    (p : W → ℝ) (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (f g : Fin (d+1) → ℝ) :
    readoutCorr word p A f g =
      matrixPair (fun s => phi (n+1) p s * f (word s.1 s.2))
        (fun s => g (word s.1 s.2)) A := by
  simp [readoutCorr,matrixPair,expectation,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem readoutCorr_poisson {W : Type} [Fintype W] [DecidableEq W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (q : Word n d → ℝ)
    (π f g : Fin (d+1) → ℝ) (hπ : ∑ a,π a=1)
    (hf : Centered π f) (hg : Centered π g)
    (hmarg : ∀ i a, massAt word p i a=π a)
    (hmom : ∑ w,p w • feature π (word w) = target q π) (h t : ℝ) :
    HasSum (fun k => poissonWeight (t/h) k *
      (if k<n+1 then (1-(k:ℝ)/(n+1:ℝ))*finiteInputLag q π f g k else 0))
      (readoutCorr word p (transition (tick (n+1) p) h t) f g) := by
  simpa only [← readoutCorr_as_pair, actual_tick_taper word p q π f g hπ hf hg hmarg hmom] using
    matrixPair_poisson (tick (n+1) p) h t
      (fun s => phi (n+1) p s * f (word s.1 s.2)) (fun s => g (word s.1 s.2))

end MZCompletion
