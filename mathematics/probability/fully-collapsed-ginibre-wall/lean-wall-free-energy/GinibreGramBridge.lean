import GinibreWall
import NilpotentTrace

open scoped BigOperators
open Matrix Polynomial MeasureTheory Set

namespace GinibreWall

noncomputable def DpolyLin (N : ℝ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun := Dpoly N
  map_add' p q := by simp [Dpoly, mul_add]
  map_smul' r p := by simp [Dpoly, mul_smul_comm]

theorem Dpoly_matrix (n : ℕ) (hn : 0 < n) (j : Fin n) :
    Dpoly n (normMode n j.val) =
      ∑ i : Fin n, shift n i j • normMode n i.val := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  by_cases hj : j.val = 0
  · have hd : (normMode (n:ℝ) j.val).natDegree < 1 := by
      rw [normMode_degree _ hn',hj]; norm_num
    have h0 := Dpoly_nilpotent (n:ℝ) 1 _ hd
    simp only [Function.iterate_one] at h0
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have he : j.val ≠ i.val+1 := by omega
    simp [shift,he]
  · let k : Fin n := ⟨j.val-1, by have := j.isLt; omega⟩
    have hk : j.val = k.val+1 := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · conv_lhs => rw [hk,Dpoly_mode _ hn']
      simp [shift,hk,Algebra.smul_def,smul_eq_C_mul]
    · intro i hi hik
      have he : j.val ≠ i.val+1 := by
        intro hj'
        apply hik
        exact Fin.ext (by omega)
      simp [shift,he]
    · simp

theorem DpolyIter_matrix (n : ℕ) (hn : 0 < n) (m : ℕ) (j : Fin n) :
    (Dpoly (n:ℝ))^[m] (normMode n j.val) =
      ∑ i : Fin n, (shift n ^ m) i j • normMode n i.val := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    change DpolyLin n (∑ i : Fin n, (shift n ^ m) i j • normMode n i.val) = _
    rw [map_sum]
    simp only [map_smul, DpolyLin, LinearMap.coe_mk, AddHom.coe_mk, Dpoly_matrix n hn,
      Finset.smul_sum]
    rw [Finset.sum_comm, pow_succ']
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul, mul_comm]

/-- The exact polynomial translation used by the public probability identity
is the action of the actual terminating Hermite matrix exponential. -/
theorem Tpoly_matrix (n : ℕ) (hn : 0 < n) (u : ℝ) (j : Fin n) :
    Tpoly n n u (normMode n j.val) =
      ∑ i : Fin n, poly n (coeff u) i j • normMode n i.val := by
  unfold Tpoly
  simp_rw [DpolyIter_matrix n hn, ← smul_eq_C_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold poly
  simp [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_smul, smul_smul, coeff]


noncomputable def modeValue (N : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (normMode N k).eval (x:ℂ) * gaussFactor N (x:ℂ)

theorem modeValue_is_real (N : ℝ) (k : ℕ) (x : ℝ) :
    modeValue N k x = ((pN N k x / Real.sqrt (wallNorm N k) *
      Real.exp (-N*x^2/2) : ℝ) : ℂ) := by
  unfold modeValue normMode gaussFactor
  rw [eval_mul, eval_C, eval_qN_real]
  simp only [Complex.norm_real, Real.norm_eq_abs,sq_abs, Complex.ofReal_mul, Complex.ofReal_div]
  ring

theorem mode_pair_integrable (N : ℝ) (hN : 0 < N) (i j : ℕ) :
    Integrable (fun x => star (modeValue N i x) * modeValue N j x) := by
  have hs : 0 < sN N := Real.sqrt_pos.2 (by positivity)
  have hs2 : sN N ^ 2 = 2*N := Real.sq_sqrt (by positivity)
  have hp := intPolyGauss (herm i * herm j)
  have hp' := hp.comp_mul_left' hs.ne'
  have h (x : ℝ) :
      star (modeValue N i x) * modeValue N j x =
      ((((sN N)⁻¹ ^ i / Real.sqrt (wallNorm N i)) *
         ((sN N)⁻¹ ^ j / Real.sqrt (wallNorm N j))) : ℝ) *
      (((herm i * herm j).eval (sN N*x) * g (sN N*x) : ℝ) : ℂ) := by
    rw [modeValue_is_real,modeValue_is_real]
    simp only [Complex.star_def,Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]
    unfold pN g
    rw [eval_mul]
    have he : -((sN N*x)^2/2) = -N*x^2/2 + -N*x^2/2 := by
      rw [mul_pow, hs2]; ring
    rw [he, Real.exp_add]
    push_cast
    ring
  simp_rw [h]
  exact hp'.ofReal.const_mul _

theorem Tpoly_modeValue (n : ℕ) (hn : 0 < n) (u y : ℝ) (j : Fin n) :
    (Tpoly n n u (normMode n j.val)).eval (y:ℂ) * gaussFactor n (y:ℂ) =
      ∑ i : Fin n, poly n (coeff u) i j * modeValue n i.val y := by
  rw [Tpoly_matrix n hn]
  simp only [eval_finset_sum, eval_smul, smul_eq_mul, Finset.sum_mul, modeValue, mul_assoc]

/-- Orthogonal integration links the actual public probability Gram to
the finite Hermite matrix Gram. No unidentified determinant is introduced. -/
theorem wallGramExp_matrix (n : ℕ) (hn : 0 < n) (a : ℝ) :
    wallGramExp n n a = fun i j =>
      ∫ u in Ici 0, ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) *
        ((poly n (coeff u)).conjTranspose * poly n (coeff u)) i j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  ext i j
  unfold wallGramExp
  apply integral_congr_ae
  filter_upwards with u
  congr 1
  let T := poly n (coeff u)
  simp_rw [Tpoly_modeValue n hn, star_sum, StarMul.star_mul, Finset.sum_mul, Finset.mul_sum]
  simp_rw [show ∀ c d e f : ℂ, (c*d)*(e*f) = (d*e)*(c*f) by intros; ring]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ =>
    (mode_pair_integrable n hn' k.val l.val).const_mul _))]
  simp_rw [integral_finset_sum _ (fun (l : Fin n) _ => (mode_pair_integrable n hn' _ l.val).const_mul _),
    integral_const_mul, modeValue, normalizedMode_orthogonal _ hn']
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · simp [Matrix.conjTranspose_apply, mul_comm]
  · intro l _ h
    have hv : k.val ≠ l.val := by
      intro e
      exact h (Fin.ext e.symm)
    simp [hv]
  · simp

#print axioms Tpoly_matrix
#print axioms wallGramExp_matrix
end GinibreWall
