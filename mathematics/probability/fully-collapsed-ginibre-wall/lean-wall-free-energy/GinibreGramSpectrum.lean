import GinibreTrueMoments

open Matrix MeasureTheory Set
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace GinibreWall

noncomputable def qform {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

noncomputable def vectorSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

theorem vectorSq_eq {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = vectorSq x := by
  simp only [dotProduct,Complex.re_sum, Pi.star_apply, vectorSq]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  change (x i * (starRingEnd ℂ) (x i)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem qform_gram_eq {ι : Type*} [Fintype ι] (T : Matrix ι ι ℂ) (x : ι → ℂ) :
    qform (T.conjTranspose*T) x = vectorSq (T *ᵥ x) := by
  rw [qform,← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,vectorSq_eq]

theorem qform_nonneg_scale {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ)
    (c : ℝ) : qform ((c:ℂ) • A) x = c * qform A x := by
  unfold qform
  rw [smul_mulVec, dotProduct_smul]
  simp [smul_eq_mul,Complex.mul_re]

theorem translation_inverse (n : ℕ) (u : ℝ) :
    poly n (coeff (-u)) * poly n (coeff u) = 1 := by
  simp only [poly_eq_exp,Complex.ofReal_neg,neg_neg]
  rw [show ((u:ℂ)*Complex.I) • shift n = -((-(u:ℂ)*Complex.I) • shift n) by
    rw [← neg_smul, neg_mul, neg_neg]]
  rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,NormedSpace.exp_zero]

theorem translation_vector_lower (n : ℕ) (hn : 0 < n) (u : ℝ) (x : Fin n → ℂ) :
    Real.exp (-(2*|u| * Real.sqrt 2)) * vectorSq x ≤ vectorSq (poly n (coeff u) *ᵥ x) := by
  let y : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv _ ℂ).symm (poly n (coeff u) *ᵥ x)
  let X : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv _ ℂ).symm x
  have h := (poly n (coeff (-u))).l2_opNorm_mulVec y
  have hx : (poly n (coeff (-u)) *ᵥ ↑y) = x := by
    change poly n (coeff (-u)) *ᵥ (poly n (coeff u) *ᵥ x) = x
    rw [mulVec_mulVec,translation_inverse,one_mulVec]
  have h1 : ‖X‖ ≤ Real.exp (|u| * Real.sqrt 2) * ‖y‖ := by
    rw [hx] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by simpa only [abs_neg] using hermite_exp_norm_le n hn (-u)) (norm_nonneg _))
  have h2 : ‖X‖^2 ≤ Real.exp (|u| * Real.sqrt 2)^2 * ‖y‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 _
  have he : Real.exp (-(2*|u| * Real.sqrt 2))*Real.exp (|u| * Real.sqrt 2)^2 = 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have hd := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-(2*|u| * Real.sqrt 2)))
  rw [← mul_assoc,he,one_mul,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hd
  exact hd


noncomputable def qformMap {ι : Type*} [DecidableEq ι] [Fintype ι] (x : ι → ℂ) :
    Matrix ι ι ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((∑ i, ∑ j, (star (x i)*x j) • matrixEntry i j :
    Matrix ι ι ℂ →L[ℂ] ℂ).restrictScalars ℝ)

theorem qformMap_eq {ι : Type*} [DecidableEq ι] [Fintype ι] (x : ι → ℂ) (A : Matrix ι ι ℂ) :
    qformMap x A = qform A x := by
  unfold qformMap qform
  change ((∑ i, ∑ j, (star (x i)*x j) • matrixEntry i j :
      Matrix ι ι ℂ →L[ℂ] ℂ) A).re = _
  simp only [
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.reCLM_apply,
    mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (star (x i)*x j)*A i j = _
  ring

theorem qform_interval {ι : Type*} [DecidableEq ι] [Fintype ι] (x : ι → ℂ)
    {F : ℝ → Matrix ι ι ℂ} {a b : ℝ} (h : IntervalIntegrable F volume a b) :
    qform (∫ u in a..b, F u) x = ∫ u in a..b, qform (F u) x := by
  simp_rw [← qformMap_eq x]
  exact ((qformMap x).intervalIntegral_comp_comm h).symm

theorem trueGramInt_hermitian (n : ℕ) (a L : ℝ) : (trueGramInt n a L).IsHermitian := by
  unfold Matrix.IsHermitian trueGramInt
  ext i j
  simp only [Matrix.conjTranspose_apply]
  have hF := (continuous_gram_integrand a (continuous_true_poly n)).intervalIntegrable (μ := volume) (0:ℝ) L
  rw [matrix_interval_entry hF j i,matrix_interval_entry hF i j]
  change (Complex.conjCLE.toContinuousLinearMap) (∫ u in (0:ℝ)..L, _) = _
  have hint : IntervalIntegrable
      (fun u : ℝ => (((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) •
         ((poly n (coeff u)).conjTranspose * poly n (coeff u))) j i) volume 0 L :=
    ((matrixEntry j i).continuous.comp (continuous_gram_integrand a (continuous_true_poly n))).intervalIntegrable (μ := volume) _ _
  have hstar := (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm hint
  rw [← hstar]
  apply intervalIntegral.integral_congr
  intro u _
  have hs : ((((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) •
        ((poly n (coeff u)).conjTranspose * poly n (coeff u)))ᴴ) =
        ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) •
        ((poly n (coeff u)).conjTranspose * poly n (coeff u)) := by
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Complex.star_def,Complex.conj_ofReal]
  exact congrFun (congrFun hs i) j

noncomputable def lowerGramConstant (a : ℝ) : ℝ :=
  Real.exp (-2*a-1-2*Real.sqrt 2)

theorem trueGramInt_form_lower (n : ℕ) (hn : 0 < n) (a L : ℝ) (ha : 0 ≤ a)
    (hL : 1 ≤ L) (x : Fin n → ℂ) :
    lowerGramConstant a * vectorSq x ≤ qform (trueGramInt n a L) x := by
  let T := fun u : ℝ => poly n (coeff u)
  let f := fun u : ℝ => Real.exp (-2*a*u-u^2/n) * vectorSq (T u *ᵥ x)
  have hf : Continuous f := by
    have hc := (qformMap x).continuous.comp (continuous_gram_integrand a (continuous_true_poly n))
    change Continuous (fun u : ℝ => qformMap x
      (((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) •
        ((poly n (coeff u)).conjTranspose * poly n (coeff u)))) at hc
    simpa only [qformMap_eq,qform_nonneg_scale,qform_gram_eq,f,T] using hc
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ vectorSq x := Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖)
  have h1 (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : lowerGramConstant a * vectorSq x ≤ f u := by
    have hu2 : u^2/(n:ℝ) ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hn1)).2 (by nlinarith [hu.1,hu.2])
    have he : lowerGramConstant a ≤ Real.exp (-2*a*u-u^2/n)*Real.exp (-(2*|u| * Real.sqrt 2)) := by
      unfold lowerGramConstant
      rw [← Real.exp_add,abs_of_nonneg hu.1]
      apply Real.exp_le_exp.mpr
      have ha1 : 2*a*u ≤ 2*a := by nlinarith [hu.2,ha]
      have hu1 : 2*u*Real.sqrt 2 ≤ 2*Real.sqrt 2 := by nlinarith [hu.2,Real.sqrt_nonneg 2]
      linarith
    calc
      _ ≤ (Real.exp (-2*a*u-u^2/n)*Real.exp (-(2*|u| * Real.sqrt 2)))*vectorSq x :=
        mul_le_mul_of_nonneg_right he hx
      _ ≤ f u := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (translation_vector_lower n hn u x) (Real.exp_nonneg _)
  have h2 : 0 ≤ ∫ u in (1:ℝ)..L, f u := by
    apply intervalIntegral.integral_nonneg_of_forall hL
    intro u
    exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have h3 : lowerGramConstant a * vectorSq x ≤ ∫ u in (0:ℝ)..1, f u := by
    have hm := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hf.intervalIntegrable (μ := volume) _ _) h1
    simpa using hm
  unfold trueGramInt
  rw [qform_interval x ((continuous_gram_integrand a (continuous_true_poly n)).intervalIntegrable (μ := volume) _ _)]
  simp_rw [qform_nonneg_scale,qform_gram_eq]
  change _ ≤ ∫ u in (0:ℝ)..L, f u
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (0:ℝ) 1)
    (hf.intervalIntegrable (1:ℝ) L)]
  linarith

theorem trueGramInt_eigenvalue_lower (n : ℕ) (hn : 0 < n) (a L : ℝ)
    (ha : 0 ≤ a) (hL : 1 ≤ L) (i : Fin n) :
    lowerGramConstant a ≤ (trueGramInt_hermitian n a L).eigenvalues i := by
  let hh := trueGramInt_hermitian n a L
  have h := trueGramInt_form_lower n hn a L ha hL (hh.eigenvectorBasis i)
  have hnorm : vectorSq (hh.eigenvectorBasis i) = 1 := by
    rw [vectorSq, ← EuclideanSpace.norm_sq_eq,hh.eigenvectorBasis.orthonormal.1 i,one_pow]
  rw [hnorm,mul_one] at h
  exact (hh.eigenvalues_eq i).symm ▸ h

theorem trueGramInt_posDef (n : ℕ) (hn : 0 < n) (a L : ℝ) (ha : 0 ≤ a) (hL : 1 ≤ L) :
    (trueGramInt n a L).PosDef := by
  rw [(trueGramInt_hermitian n a L).posDef_iff_eigenvalues_pos]
  intro i
  exact (Real.exp_pos _).trans_le (trueGramInt_eigenvalue_lower n hn a L ha hL i)

#print axioms trueGramInt_eigenvalue_lower
#print axioms trueGramInt_posDef
end GinibreWall
