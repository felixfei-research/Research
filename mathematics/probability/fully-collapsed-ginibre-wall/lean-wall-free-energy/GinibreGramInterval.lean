import GinibreTrueNorm

open Matrix Set MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace GinibreWall

theorem matrix_entry_norm_le {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (Pi.single j 1)
  let x : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (A *ᵥ e)
  have hx : x i = A i j := by
    change (A *ᵥ Pi.single j 1) i = _
    simp
  have he : ‖e‖ = 1 := by
    change ‖EuclideanSpace.single j (1:ℂ)‖ = 1
    rw [EuclideanSpace.norm_single,norm_one]
  have hcoord : ‖x i‖ ≤ ‖x‖ := by
    rw [EuclideanSpace.norm_eq]
    apply le_trans (show ‖x i‖ ≤ Real.sqrt (‖x i‖^2) by rw [Real.sqrt_sq (norm_nonneg _)])
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ i))
  have hmat := A.l2_opNorm_mulVec e
  rw [he,mul_one] at hmat
  exact hx ▸ hcoord.trans hmat

noncomputable def matrixEntry {ι : Type*} [DecidableEq ι] [Fintype ι] (i j : ι) :
    Matrix ι ι ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by simpa using matrix_entry_norm_le A i j)

theorem matrix_interval_entry {ι : Type*} [DecidableEq ι] [Fintype ι]
    {F : ℝ → Matrix ι ι ℂ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) (i j : ι) :
    (∫ u in a..b, F u) i j = ∫ u in a..b, F u i j :=
  (matrixEntry i j).intervalIntegral_comp_comm hF |>.symm

theorem normalized_trace_norm_le (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.trace / (n:ℂ)‖ ≤ ‖A‖ := by
  have hNp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hNp,Matrix.trace]
  calc
    _ ≤ ∑ i : Fin n, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, ‖A‖ := Finset.sum_le_sum (fun i _ => matrix_entry_norm_le A i i)
    _ = _ := by simp [mul_comm]

noncomputable def trueGramInt (n : ℕ) (a L : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∫ u in 0..L, ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) •
    ((poly n (coeff u)).conjTranspose * poly n (coeff u))

noncomputable def tayGramInt (n m : ℕ) (a L : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∫ u in 0..L, ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) • ((tay n m u).conjTranspose * tay n m u)

theorem continuous_tay (n m : ℕ) : Continuous (tay n m) := by
  unfold tay
  apply continuous_finset_sum
  intro k _
  exact (show Continuous (fun u : ℝ => coeff u k.val) by unfold coeff; fun_prop).smul continuous_const

theorem continuous_true_poly (n : ℕ) : Continuous (fun u : ℝ => poly n (coeff u)) := by
  have h (u : ℝ) : poly n (coeff u) = tay n n u := by
    unfold poly tay
    rw [Fin.sum_univ_eq_sum_range (fun k => coeff u k • shift n ^ k)]
  simp_rw [h]
  exact continuous_tay n n

theorem continuous_gram_integrand {n : ℕ} (a : ℝ)
    {T : ℝ → Matrix (Fin n) (Fin n) ℂ} (hT : Continuous T) :
    Continuous (fun u : ℝ => ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) •
      ((T u).conjTranspose * T u)) := by
  exact (Complex.continuous_ofReal.comp (by fun_prop)).smul (hT.star.mul hT)

theorem tayGramInt_eq (n m : ℕ) (a L : ℝ) : tayGramInt n m a L = tayGram n m a L := by
  unfold tayGramInt tayGram
  ext i j
  rw [matrix_interval_entry ((continuous_gram_integrand a (continuous_tay n m)).intervalIntegrable _ _) i j]
  rfl

theorem trueGramInt_approx (n m : ℕ) (hn : 0 < n) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    ‖trueGramInt n a L - tayGram n m a L‖ ≤
      (2*Real.exp (L*Real.sqrt 2)) * scalarTaylorTail (L*Real.sqrt 2) m * L := by
  rw [← tayGramInt_eq, trueGramInt, tayGramInt,
    ← intervalIntegral.integral_sub ((continuous_gram_integrand a (continuous_true_poly n)).intervalIntegrable _ _)
      ((continuous_gram_integrand a (continuous_tay n m)).intervalIntegrable _ _)]
  convert intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := L)
    (C := (2*Real.exp (L*Real.sqrt 2)) * scalarTaylorTail (L*Real.sqrt 2) m) ?_ using 1
  · simp [abs_of_nonneg hL]
  intro u hu
  rw [uIoc_of_le hL] at hu
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-2*a*u-u^2/n) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by
      have hp : 0 ≤ 2*a*u := by have := hu.1.le; positivity
      have hq : 0 ≤ u^2/(n:ℝ) := by positivity
      linarith)
  calc
    _ ≤ 1 * ‖(poly n (coeff u)).conjTranspose * poly n (coeff u) -
        (tay n m u).conjTranspose * tay n m u‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hermite_gram_approx n m hn u L (by simpa [abs_of_nonneg hu.1.le] using hu.2)


theorem hermiteGram_interval_norm (n : ℕ) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (T : ℝ → Matrix (Fin n) (Fin n) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ u ∈ Ioc 0 L, ‖T u‖ ≤ M) :
    ‖∫ u in 0..L, ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) • ((T u).conjTranspose * T u)‖ ≤ M^2*L := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := L)
    (f := fun u : ℝ => ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) • ((T u).conjTranspose * T u))
    (C := M^2) ?_
  · simpa [abs_of_nonneg hL] using h
  intro u hu
  rw [uIoc_of_le hL] at hu
  have he : Real.exp (-2*a*u-u^2/n) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by
      have hp : 0 ≤ 2*a*u := by have := hu.1.le; positivity
      have hq : 0 ≤ u^2/(n:ℝ) := by positivity
      linarith)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    l2_opNorm_conjTranspose_mul_self]
  calc
    _ ≤ 1 * (M*M) := mul_le_mul he (mul_le_mul (hT u hu) (hT u hu) (norm_nonneg _) hM)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = _ := by ring

theorem true_and_taylor_gram_bounded (n m : ℕ) (hn : 0 < n) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    ‖trueGramInt n a L‖ ≤ (Real.exp (L*Real.sqrt 2))^2 * L ∧
    ‖tayGram n m a L‖ ≤ (Real.exp (L*Real.sqrt 2))^2 * L := by
  rw [← tayGramInt_eq, trueGramInt, tayGramInt]
  constructor
  · apply hermiteGram_interval_norm n a L ha hL _ _ (Real.exp_nonneg _)
    intro u hu
    refine (hermite_exp_norm_le n hn u).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg hu.1.le]
    gcongr
    exact hu.2
  · apply hermiteGram_interval_norm n a L ha hL _ _ (Real.exp_nonneg _)
    intro u hu
    refine (hermite_tay_norm_le n m hn u).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg hu.1.le]
    gcongr
    exact hu.2

theorem matrix_pow_perturb {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) (R : ℝ) (hR : 1 ≤ R) (ha : ‖A‖ ≤ R) (hb : ‖B‖ ≤ R) (p : ℕ) :
    ‖A^p-B^p‖ ≤ (p:ℝ)*R^p*‖A-B‖ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  induction p with
  | zero => simp
  | succ p ih =>
    have he : A^(p+1)-B^(p+1) = A^p*(A-B)+(A^p-B^p)*B := by rw [pow_succ,pow_succ]; noncomm_ring
    have hp : ‖A^p‖ ≤ R^p :=
      (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)
    have hpow : R^p ≤ R^(p+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hR0 _) hR
    rw [he]
    calc
      _ ≤ ‖A^p*(A-B)‖+‖(A^p-B^p)*B‖ := norm_add_le _ _
      _ ≤ R^p*‖A-B‖ + (((p:ℝ)*R^p)*‖A-B‖)*R := add_le_add
        ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
        ((l2_opNorm_mul _ _).trans (mul_le_mul ih hb (norm_nonneg _) (by positivity)))
      _ ≤ R^(p+1)*‖A-B‖ + (((p:ℝ)*R^p)*‖A-B‖)*R := by gcongr
      _ = _ := by push_cast; rw [pow_succ]; ring

theorem interval_gram_trace_approx (n m p : ℕ) (hn : 0 < n) (a L : ℝ)
    (ha : 0 ≤ a) (hL : 0 ≤ L) :
    let R := max 1 (Real.exp (L*Real.sqrt 2)^2 * L)
    ‖(trueGramInt n a L ^ p).trace / (n:ℂ) - (tayGram n m a L ^ p).trace / (n:ℂ)‖ ≤
      ((p:ℝ)*R^p)*((2*Real.exp (L*Real.sqrt 2))*scalarTaylorTail (L*Real.sqrt 2) m*L) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  dsimp only
  let R := max 1 (Real.exp (L*Real.sqrt 2)^2 * L)
  have hb := true_and_taylor_gram_bounded n m hn a L ha hL
  rw [← sub_div,← Matrix.trace_sub]
  refine (normalized_trace_norm_le n hn _).trans ?_
  refine (matrix_pow_perturb _ _ R (le_max_left _ _) (hb.1.trans (le_max_right _ _))
    (hb.2.trans (le_max_right _ _)) p).trans ?_
  exact mul_le_mul_of_nonneg_left (trueGramInt_approx n m hn a L ha hL) (by positivity)

#print axioms trueGramInt_approx
#print axioms interval_gram_trace_approx
end GinibreWall
