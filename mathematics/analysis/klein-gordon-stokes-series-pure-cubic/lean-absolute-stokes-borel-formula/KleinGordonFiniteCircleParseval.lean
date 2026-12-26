import KleinGordonActualDerivativeTaylor

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
set_option maxHeartbeats 1500000

noncomputable def circleChar (n : ℤ) (θ : ℝ) : ℂ := Complex.exp ((n:ℂ)*Complex.I*(θ:ℂ))

theorem circleChar_continuous (n : ℤ) : Continuous (circleChar n) := by 
  unfold circleChar
  fun_prop

theorem circleChar_norm (n : ℤ) (θ : ℝ) : ‖circleChar n θ‖=1 := by
  rw [circleChar,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem circleChar_conj (n : ℤ) (θ : ℝ) : starRingEnd ℂ (circleChar n θ)=circleChar (-n) θ := by
  unfold circleChar
  rw [←Complex.exp_conj]
  simp

theorem circleChar_mul (i j : ℤ) (θ : ℝ) : circleChar i θ*circleChar j θ=circleChar (i+j) θ := by
  rw [circleChar,circleChar,circleChar,←Complex.exp_add]
  push_cast
  congr 1
  ring

theorem circleChar_integral (n : ℤ) :
    (∫ θ : ℝ in 0..2*Real.pi,circleChar n θ)=if n=0 then (2*Real.pi:ℝ) else 0 := by
  by_cases hn : n=0
  · subst n
    simp [circleChar]
  · rw [if_neg hn]
    unfold circleChar
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero)]
    have he : (n:ℂ)*Complex.I*((2*Real.pi:ℝ):ℂ)=(n:ℂ)*(2*Real.pi*Complex.I) := by push_cast;ring
    rw [he,Complex.exp_int_mul_two_pi_mul_I]
    simp

noncomputable def circlePolynomial (b : ℕ→ℂ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.range N,b m*circleChar (m:ℤ) θ

theorem circlePolynomial_continuous (b : ℕ→ℂ) (N : ℕ) : Continuous (circlePolynomial b N) := by
  unfold circlePolynomial
  exact continuous_finset_sum _ (fun _ _=>continuous_const.mul (circleChar_continuous _))

/-- Direct finite-circle orthogonality with no external Fourier analysis
assumptions. -/
theorem finite_circle_parseval (b : ℕ→ℂ) (N : ℕ) :
    (∫ θ : ℝ in 0..2*Real.pi, ‖circlePolynomial b N θ‖^2) =
      (2*Real.pi)*(∑ m ∈ Finset.range N,‖b m‖^2) := by
  let F := fun i j : ℕ=>fun θ : ℝ=>starRingEnd ℂ (b i)*b j*circleChar ((j:ℤ)-i) θ
  have hcont : ∀ i j,Continuous (F i j) := fun _ _=>continuous_const.mul (circleChar_continuous _)
  have he : ∀ θ : ℝ, ((‖circlePolynomial b N θ‖^2:ℝ):ℂ)=∑ i ∈ Finset.range N,∑ j ∈ Finset.range N,F i j θ := by
    intro θ
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    unfold circlePolynomial
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul,circleChar_conj,F]
    rw [show starRingEnd ℂ (b i)*circleChar (-((i:ℕ):ℤ)) θ*(b j*circleChar (j:ℤ) θ) =
      (starRingEnd ℂ (b i)*b j)*(circleChar (-((i:ℕ):ℤ)) θ*circleChar (j:ℤ) θ) by ring,
      circleChar_mul]
    congr 2
    omega
  have hi : ∀ i j, (∫ θ : ℝ in 0..2*Real.pi,F i j θ) =
      if i=j then ((2*Real.pi:ℝ):ℂ)*(‖b i‖^2:ℝ) else 0 := by
    intro i j
    unfold F
    rw [intervalIntegral.integral_const_mul,circleChar_integral]
    by_cases hij : i=j
    · subst j
      simp only [sub_self,ite_true,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
      ring
    · have hne : (j:ℤ)-(i:ℤ)≠0 := by omega
      simp [hij,hne]
  have hI : (∫ θ : ℝ in 0..2*Real.pi, ((‖circlePolynomial b N θ‖^2:ℝ):ℂ)) =
      ∑ i ∈ Finset.range N,∑ j ∈ Finset.range N, (∫ θ : ℝ in 0..2*Real.pi,F i j θ) := by
    simp_rw [he]
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [intervalIntegral.integral_finset_sum]
      exact fun j hj=>(hcont i j).intervalIntegrable _ _
    · exact fun i hi=>(continuous_finset_sum _ (fun j hj=>hcont i j)).intervalIntegrable _ _
  have hSumm : (∑ i ∈ Finset.range N,∑ j ∈ Finset.range N, (∫ θ : ℝ in 0..2*Real.pi,F i j θ)) =
      ((2*Real.pi)*∑ i ∈ Finset.range N,‖b i‖^2:ℝ) := by
    simp_rw [hi]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Ne.symm hji]
    · simp [hi]
  rw [hSumm] at hI
  rw [intervalIntegral.integral_ofReal] at hI
  exact_mod_cast hI

end KGActual
#print axioms KGActual.finite_circle_parseval
