import GinibreGramInterval

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology BigOperators

namespace GinibreWall

noncomputable def diskSymbol (t θ : ℝ) : ℂ :=
  (Real.sqrt (2*t) : ℂ) * Complex.exp ((θ:ℂ)*Complex.I)

noncomputable def trueDiskGram (a L t θ : ℝ) : ℂ :=
  ∫ u in 0..L, (Real.exp (-2*a*u):ℂ) *
    (star (Complex.exp ((-(u:ℂ)*Complex.I)*diskSymbol t θ)) *
      Complex.exp ((-(u:ℂ)*Complex.I)*diskSymbol t θ))

noncomputable def scalarTay (m : ℕ) (u : ℝ) (d : ℂ) : ℂ :=
  ∑ k : Fin m, coeff u k.val * d^k.val

theorem diskWord_letter (b : Bool) (t θ : ℝ) :
    diskWord [b] t θ = if b then diskSymbol t θ else star (diskSymbol t θ) := by
  cases b
  · simp only [Bool.false_eq_true,if_false,diskWord,diskSymbol,List.length_cons,List.length_nil,
      Nat.zero_add,pow_one,displacement,add_zero,Int.reduceNeg,Complex.star_def,map_mul,
      Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I]
    push_cast
    ring_nf
  · simp only [if_true,diskWord,diskSymbol,List.length_cons,List.length_nil,
      Nat.zero_add,pow_one,displacement,add_zero,Int.cast_one,one_mul,mul_comm Complex.I]

theorem diskWord_replicate (b : Bool) (k : ℕ) (t θ : ℝ) :
    diskWord (List.replicate k b) t θ = (diskWord [b] t θ)^k := by
  induction k with
  | zero => simp [diskWord,displacement]
  | succ k ih =>
    rw [List.replicate_succ, show b::List.replicate k b = [b] ++ List.replicate k b from rfl,
      diskWord_append,ih,pow_succ']

theorem pairWord_disk {m : ℕ} (k l : Fin m) (t θ : ℝ) :
    diskWord (pairWord k l) t θ =
      star (diskSymbol t θ)^k.val * diskSymbol t θ ^ l.val := by
  simp [pairWord,diskWord_append,diskWord_replicate,diskWord_letter]

theorem tayDiskGram_integral (m : ℕ) (a L t θ : ℝ) :
    tayDiskGram m a L t θ = ∫ u in 0..L, (Real.exp (-2*a*u):ℂ) *
      (star (scalarTay m u (diskSymbol t θ)) * scalarTay m u (diskSymbol t θ)) := by
  let d := diskSymbol t θ
  have hint (k l : Fin m) : IntervalIntegrable
      (fun u : ℝ => (Real.exp (-2*a*u):ℂ) * star (coeff u k.val) * coeff u l.val)
      volume 0 L := by
    apply Continuous.intervalIntegrable
    unfold coeff
    exact (((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (continuous_star.comp (by fun_prop))).mul (by fun_prop))
  let F (k l : Fin m) (u : ℝ) := (Real.exp (-2*a*u):ℂ) * star (coeff u k.val) *
    coeff u l.val * (star d^k.val * d^l.val)
  have hF (k l : Fin m) : IntervalIntegrable (F k l) volume 0 L := (hint k l).mul_const _
  have H (k : Fin m) : IntervalIntegrable (fun u => ∑ l : Fin m, F k l u) volume 0 L := by
    rw [show (fun u => ∑ l : Fin m, F k l u) = ∑ l : Fin m, F k l by
      funext u; simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum (f := F k) Finset.univ (fun l _ => hF k l)
  have he (u : ℝ) : (Real.exp (-2*a*u):ℂ) *
      (star (scalarTay m u d) * scalarTay m u d) = ∑ k : Fin m, ∑ l : Fin m, F k l u := by
    unfold scalarTay F
    simp_rw [star_sum,star_mul,star_pow,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  unfold tayDiskGram
  simp_rw [pairWord_disk]
  change _ = ∫ u in (0:ℝ)..L, (Real.exp (-2*a*u):ℂ) * (star (scalarTay m u d) * scalarTay m u d)
  simp_rw [he]
  calc
    _ = ∑ k : Fin m, ∑ l : Fin m, ∫ u in (0:ℝ)..L, F k l u := by
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      unfold F infinitePairCoeff
      rw [intervalIntegral.integral_mul_const]
    _ = _ := by
      have h1 := intervalIntegral.integral_finset_sum (s := Finset.univ)
        (f := fun k u => ∑ l : Fin m, F k l u) (fun k _ => H k)
      rw [h1]
      apply Finset.sum_congr rfl; intro k _
      exact (intervalIntegral.integral_finset_sum (s := Finset.univ) (f := F k) (fun l _ => hF k l)).symm


theorem diskSymbol_norm (t θ : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖diskSymbol t θ‖ ≤ Real.sqrt 2 := by
  unfold diskSymbol
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im, mul_zero,zero_mul,sub_zero,Real.exp_zero,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem scalarTay_exp_approx (m : ℕ) (u L : ℝ) (d : ℂ)
    (hu : |u| ≤ L) (hd : ‖d‖ ≤ Real.sqrt 2) :
    ‖Complex.exp ((-(u:ℂ)*Complex.I)*d) - scalarTay m u d‖ ≤
      scalarTaylorTail (L*Real.sqrt 2) m := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ => (-(u:ℂ)*Complex.I)*d)
  have hA : ‖A‖ ≤ L*Real.sqrt 2 := by
    have hL : 0 ≤ L := (abs_nonneg u).trans hu
    apply diagonal_norm_bound _ _ (by positivity)
    intro i
    simp only [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hu hd (norm_nonneg _) ((abs_nonneg u).trans hu)
  have e := exp_taylor_tail_norm 1 m (by decide) A _ hA
  let S := ∑ k ∈ Finset.range m, ((k.factorial:ℂ)⁻¹) • A^k
  have e1 := matrix_entry_norm_le (NormedSpace.exp ℂ A - S) 0 0
  have hex : (NormedSpace.exp ℂ A) 0 0 = Complex.exp ((-(u:ℂ)*Complex.I)*d) := by
    dsimp only [A]
    rw [Matrix.exp_diagonal,Matrix.diagonal_apply_eq]
    rw [Pi.coe_exp]
    exact congrFun Complex.exp_eq_exp_ℂ _ |>.symm
  have hs : S 0 0 = scalarTay m u d := by
    have hm (k : ℕ) : A^k = Matrix.diagonal (fun _ => ((-(u:ℂ)*Complex.I)*d)^k) := by
      change ((Matrix.diagonalRingHom (Fin 1) ℂ) _)^k = _
      rw [← map_pow]
      rfl
    unfold S scalarTay
    rw [Fin.sum_univ_eq_sum_range (fun k => coeff u k * d^k)]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hm,Matrix.diagonal_apply_eq,coeff,
      mul_pow,div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intro k _
    -- scalar factors commute
    ring
  rw [Matrix.sub_apply,hex,hs] at e1
  exact e1.trans e

theorem scalarTay_norm_bound (m : ℕ) (u : ℝ) (d : ℂ)
    (hd : ‖d‖ ≤ Real.sqrt 2) :
    ‖scalarTay m u d‖ ≤ Real.exp (|u| *Real.sqrt 2) := by
  let R := |u| *Real.sqrt 2
  have hR : 0 ≤ R := by positivity
  have he : (∑' k : ℕ, R^k/(k.factorial:ℝ)) = Real.exp R := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum]
    congr 1
    funext k
    simp [div_eq_mul_inv,mul_comm,smul_eq_mul]
  unfold scalarTay
  rw [Fin.sum_univ_eq_sum_range (fun k => coeff u k * d^k),← he]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))).trans
    ((scalarTaylor_summable R hR).sum_le_tsum _ (fun k _ => by positivity))
  rw [norm_mul,norm_pow,coeff_norm,div_eq_mul_inv,mul_pow,div_eq_mul_inv]
  calc
    _ ≤ (|u|^k*(k.factorial:ℝ)⁻¹)*(Real.sqrt 2)^k := by gcongr
    _ = _ := by ring

theorem scalarGram_integrand_approx (m : ℕ) (u L : ℝ) (d : ℂ)
    (hu : |u| ≤ L) (hd : ‖d‖ ≤ Real.sqrt 2) :
    ‖star (Complex.exp ((-(u:ℂ)*Complex.I)*d)) * Complex.exp ((-(u:ℂ)*Complex.I)*d) -
        star (scalarTay m u d) * scalarTay m u d‖ ≤
       (2*Real.exp (L*Real.sqrt 2)) * scalarTaylorTail (L*Real.sqrt 2) m := by
  let X := Complex.exp ((-(u:ℂ)*Complex.I)*d)
  let Y := scalarTay m u d
  let B := Real.exp (L*Real.sqrt 2)
  let E := scalarTaylorTail (L*Real.sqrt 2) m
  have hx : ‖X‖ ≤ B := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    simp only [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hu hd (norm_nonneg _) ((abs_nonneg u).trans hu)
  have hy : ‖Y‖ ≤ B := (scalarTay_norm_bound m u d hd).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)))
  have hxy : ‖X-Y‖ ≤ E := scalarTay_exp_approx m u L d hu hd
  have hE : 0 ≤ E := (norm_nonneg _).trans hxy
  change ‖star X*X-star Y*Y‖ ≤ (2*B)*E
  have he : star X*X-star Y*Y = (star X-star Y)*X+star Y*(X-Y) := by ring
  rw [he,← star_sub]
  calc
    _ ≤ ‖star (X-Y)*X‖+‖star Y*(X-Y)‖ := norm_add_le _ _
    _ ≤ E*B+B*E := by
      rw [norm_mul,norm_mul,norm_star,norm_star]
      gcongr
    _ = _ := by ring


theorem trueDiskGram_approx (m : ℕ) (a L t θ : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖trueDiskGram a L t θ - tayDiskGram m a L t θ‖ ≤
      (2*Real.exp (L*Real.sqrt 2)) * scalarTaylorTail (L*Real.sqrt 2) m * L := by
  rw [tayDiskGram_integral,trueDiskGram]
  have hF : Continuous (fun u : ℝ => Complex.exp ((-(u:ℂ)*Complex.I)*diskSymbol t θ)) := by fun_prop
  have hQ : Continuous (fun u : ℝ => scalarTay m u (diskSymbol t θ)) := by
    unfold scalarTay
    apply continuous_finset_sum
    intro k _
    unfold coeff
    fun_prop
  have hG : Continuous (fun u : ℝ => (Real.exp (-2*a*u):ℂ)) := by fun_prop
  have h1 : IntervalIntegrable
      (fun u : ℝ => (Real.exp (-2*a*u):ℂ) *
        (star (Complex.exp ((-(u:ℂ)*Complex.I)*diskSymbol t θ)) *
          Complex.exp ((-(u:ℂ)*Complex.I)*diskSymbol t θ))) volume 0 L := by
    simpa only [Function.comp_apply] using
      (hG.mul ((continuous_star.comp hF).mul hF)).intervalIntegrable (0:ℝ) L
  have h2 : IntervalIntegrable
      (fun u : ℝ => (Real.exp (-2*a*u):ℂ) *
        (star (scalarTay m u (diskSymbol t θ)) * scalarTay m u (diskSymbol t θ))) volume 0 L := by
    simpa only [Function.comp_apply] using
      (hG.mul ((continuous_star.comp hQ).mul hQ)).intervalIntegrable (0:ℝ) L
  rw [← intervalIntegral.integral_sub h1 h2]
  convert intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := L)
    (C := (2*Real.exp (L*Real.sqrt 2)) * scalarTaylorTail (L*Real.sqrt 2) m) ?_ using 1
  · simp [abs_of_nonneg hL]
  intro u hu
  rw [uIoc_of_le hL] at hu
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-2*a*u) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hp : 0 ≤ 2*a*u := by have := hu.1.le; positivity
    linarith
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (by
    rw [one_mul]
    exact scalarGram_integrand_approx m u L _ (by simpa [abs_of_nonneg hu.1.le] using hu.2)
      (diskSymbol_norm t θ ht ht1))

theorem scalarDisk_gram_norm {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (T : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ u ∈ Ioc 0 L, ‖T u‖ ≤ M) :
    ‖∫ u in 0..L, (Real.exp (-2*a*u):ℂ) * (star (T u)*T u)‖ ≤ M^2*L := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := L)
    (f := fun u : ℝ => (Real.exp (-2*a*u):ℂ) * (star (T u)*T u)) (C := M^2) ?_
  · simpa [abs_of_nonneg hL] using h
  intro u hu
  rw [uIoc_of_le hL] at hu
  have he : Real.exp (-2*a*u) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hp : 0 ≤ 2*a*u := by have := hu.1.le; positivity
    linarith
  change ‖(Real.exp (-2*a*u):ℂ) * (star (T u)*T u)‖ ≤ M^2
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ 1 * (M*M) := mul_le_mul he (mul_le_mul (hT u hu) (hT u hu) (norm_nonneg _) hM)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = _ := by ring

theorem true_and_tayDiskGram_bounded (m : ℕ) (a L t θ : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖trueDiskGram a L t θ‖ ≤ (Real.exp (L*Real.sqrt 2))^2 * L ∧
    ‖tayDiskGram m a L t θ‖ ≤ (Real.exp (L*Real.sqrt 2))^2 * L := by
  unfold trueDiskGram
  rw [tayDiskGram_integral]
  constructor
  · apply scalarDisk_gram_norm ha hL _ _ (Real.exp_nonneg _)
    intro u hu
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1.le,
      Complex.norm_I,mul_one]
    exact mul_le_mul hu.2 (diskSymbol_norm t θ ht ht1) (norm_nonneg _) hL
  · apply scalarDisk_gram_norm ha hL _ _ (Real.exp_nonneg _)
    intro u hu
    refine (scalarTay_norm_bound m u _ (diskSymbol_norm t θ ht ht1)).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg hu.1.le]
    gcongr
    exact hu.2

theorem complex_pow_perturb (A B : ℂ) (R : ℝ) (hR : 1 ≤ R) (ha : ‖A‖ ≤ R) (hb : ‖B‖ ≤ R)
    (p : ℕ) : ‖A^p-B^p‖ ≤ (p:ℝ)*R^p*‖A-B‖ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  induction p with
  | zero => simp
  | succ p ih =>
    have he : A^(p+1)-B^(p+1) = A^p*(A-B)+(A^p-B^p)*B := by rw [pow_succ,pow_succ]; ring
    have hp : ‖A^p‖ ≤ R^p :=
      (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)
    have hpow : R^p ≤ R^(p+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hR0 _) hR
    rw [he]
    calc
      _ ≤ ‖A^p*(A-B)‖+‖(A^p-B^p)*B‖ := norm_add_le _ _
      _ ≤ R^p*‖A-B‖ + (((p:ℝ)*R^p)*‖A-B‖)*R := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
          (mul_le_mul ih hb (norm_nonneg _) (by positivity))
      _ ≤ R^(p+1)*‖A-B‖ + (((p:ℝ)*R^p)*‖A-B‖)*R := by gcongr
      _ = _ := by push_cast; rw [pow_succ]; ring

theorem interval_disk_power_approx (m p : ℕ) (a L t θ : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let R := max 1 (Real.exp (L*Real.sqrt 2)^2 * L)
    ‖trueDiskGram a L t θ ^ p - tayDiskGram m a L t θ ^ p‖ ≤
      ((p:ℝ)*R^p)*((2*Real.exp (L*Real.sqrt 2))*scalarTaylorTail (L*Real.sqrt 2) m*L) := by
  dsimp only
  let R := max 1 (Real.exp (L*Real.sqrt 2)^2 * L)
  have hb := true_and_tayDiskGram_bounded m a L t θ ha hL ht ht1
  refine (complex_pow_perturb _ _ R (le_max_left _ _) (hb.1.trans (le_max_right _ _))
    (hb.2.trans (le_max_right _ _)) p).trans ?_
  exact mul_le_mul_of_nonneg_left (trueDiskGram_approx m a L t θ ha hL ht ht1) (by positivity)

#print axioms tayDiskGram_integral
#print axioms interval_disk_power_approx
end GinibreWall
