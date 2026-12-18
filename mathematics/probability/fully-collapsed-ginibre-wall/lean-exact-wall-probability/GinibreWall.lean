import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
open Set MeasureTheory
open scoped Real ComplexConjugate
noncomputable section
namespace GinibreWall
lemma radial_full (N : ℝ) (hN : 0 < N) (k : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2*k) * Real.exp (-N * ‖z‖ ^ 2)) =
      Real.pi * (k.factorial : ℝ) / N ^ (k+1) := by
  have e := Complex.integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := (2*k : ℝ)) (b := N) (by norm_num) (by have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith) hN
  have hq : ((2*(k:ℝ)+2)/2) = (↑(k+1):ℝ) := by push_cast; ring
  have hq' : -(2*(k:ℝ)+2)/2 = -(↑(k+1):ℝ) := by push_cast; ring
  have hcast : (↑(2*k):ℝ) = 2*(k:ℝ) := by push_cast; rfl
  rw [← hcast] at e
  simp only [Real.rpow_natCast, Real.rpow_two] at e
  rw [hcast, hq, hq', Real.rpow_neg hN.le, Real.rpow_natCast, Nat.cast_succ, Real.Gamma_nat_eq_factorial] at e
  convert e using 1; ring
lemma exp_compare_edge (j k : ℕ) :
    Complex.exp (((j:ℂ)-k)*Complex.I*Real.pi) =
    Complex.exp (((j:ℂ)-k)*Complex.I*(-(Real.pi:ℂ))) := by
  have hπ : Complex.exp ((Real.pi:ℂ)*Complex.I) = -1 := by
    rw [Complex.exp_mul_I]; simp
  have hπ' : Complex.exp (-(Real.pi:ℂ)*Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, hπ]; norm_num
  calc
    _ = Complex.exp ((j:ℂ) * ((Real.pi:ℂ)*Complex.I)) *
        Complex.exp ((k:ℂ) * (-(Real.pi:ℂ)*Complex.I)) := by rw [← Complex.exp_add]; ring_nf
    _ = (-1 : ℂ)^j * (-1)^k := by rw [Complex.exp_nat_mul, Complex.exp_nat_mul, hπ,hπ']
    _ = Complex.exp ((j:ℂ) * (-(Real.pi:ℂ)*Complex.I)) *
        Complex.exp ((k:ℂ) * ((Real.pi:ℂ)*Complex.I)) := by rw [Complex.exp_nat_mul, Complex.exp_nat_mul, hπ,hπ']
    _ = _ := by rw [← Complex.exp_add]; ring_nf

lemma angular_orthogonal {j k : ℕ} (h : j ≠ k) :
    ∫ t in Ioo (-Real.pi) Real.pi, Complex.exp (((j:ℂ)-k)*Complex.I*t) = 0 := by
  have hc : (((j:ℂ)-k)*Complex.I) ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_exp_mul_complex hc, Complex.ofReal_neg, exp_compare_edge]
  simp

def mixed (N : ℝ) (j k : ℕ) (z : ℂ) : ℂ :=
    z^j * (star z)^k * ((Real.exp (-N*‖z‖^2) : ℝ) : ℂ)

lemma polar_value (N : ℝ) (j k : ℕ) (r t : ℝ) (hr : 0 < r) :
    r • mixed N j k (Complex.polarCoord.symm (r,t)) =
      (((r^(j+k+1) * Real.exp (-N*r^2) : ℝ) : ℂ)) *
        Complex.exp (((j:ℂ)-k)*Complex.I*t) := by
  have hpolar : Complex.polarCoord.symm (r,t) =
      (r:ℂ) * Complex.exp ((t:ℂ)*Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp
  have hnorm : ‖Complex.polarCoord.symm (r,t)‖ = r := by
    simp [abs_of_pos hr]
  have hstar : star (Complex.polarCoord.symm (r,t)) =
      (r:ℂ) * Complex.exp (-((t:ℂ)*Complex.I)) := by
    rw [hpolar, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 1
    simp
  rw [mixed, hnorm, hstar, hpolar, mul_pow, mul_pow, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, pow_succ]
  have e : Complex.exp (((j:ℂ)-k)*Complex.I*t) =
      Complex.exp ((j:ℂ)*((t:ℂ)*Complex.I)) * Complex.exp ((k:ℂ)*(-((t:ℂ)*Complex.I))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e]
  ring

lemma mixed_offdiag (N : ℝ) {j k : ℕ} (hjk : j ≠ k) :
    ∫ z : ℂ, mixed N j k z = 0 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (((p.1^(j+k+1) * Real.exp (-N*p.1^2) : ℝ) : ℂ)) *
          Complex.exp (((j:ℂ)-k)*Complex.I*p.2) :=
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        (fun p hp => polar_value N j k p.1 p.2 hp.1)
    _ = 0 := by
      rw [MeasureTheory.Measure.volume_eq_prod,
        setIntegral_prod_mul
          (fun r : ℝ => ((r^(j+k+1) * Real.exp (-N*r^2):ℝ):ℂ))
          (fun t : ℝ => Complex.exp (((j:ℂ)-k)*Complex.I*t)),
        angular_orthogonal hjk, mul_zero]
lemma mixed_diag (N : ℝ) (hN : 0 < N) (k : ℕ) :
    ∫ z : ℂ, mixed N k k z = ((Real.pi * (k.factorial : ℝ) / N ^ (k+1) : ℝ) : ℂ) := by
  have e (z : ℂ) : mixed N k k z = ((‖z‖ ^ (2*k) * Real.exp (-N * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [mixed, Complex.star_def, ← mul_pow, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_pow, ← pow_mul]
  simp only [e, integral_complex_ofReal, radial_full N hN k]
lemma mixed_integrable (N : ℝ) (hN : 0 < N) (j k : ℕ) :
    Integrable (mixed N j k) := by
  apply (integrable_norm_iff (by
    apply Continuous.aestronglyMeasurable
    unfold mixed
    fun_prop)).mp
  by_contra hn
  have e (z : ℂ) : ‖mixed N j k z‖ = ‖z‖^(j+k) * Real.exp (-N*‖z‖^2) := by
    simp only [mixed, norm_mul, norm_pow, Complex.star_def, Complex.norm_conj, Complex.norm_real,
      ← pow_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp_rw [e] at hn
  have eg := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2)
    (q := ((j+k:ℕ):ℝ)) (b := N) (by norm_num)
    (by have := Nat.cast_nonneg (α:=ℝ) (j+k); linarith) hN
  simp only [Real.rpow_natCast, Real.rpow_two] at eg
  rw [integral_undef hn] at eg
  have zpos : 0 < Real.Gamma ((((j+k:ℕ):ℝ)+2)/2) := Real.Gamma_pos_of_pos (by positivity)
  have hz : 0 < (2 * Real.pi / 2) * N ^ (-((↑(j+k):ℝ)+2)/2) *
      Real.Gamma (((↑(j+k):ℝ)+2)/2) := mul_pos
    (mul_pos (by positivity) (Real.rpow_pos_of_pos hN _)) zpos
  exact hz.ne' eg.symm

open Polynomial in
lemma polyGauss_int (N : ℝ) (hN : 0 < N) (p q : ℂ[X]) :
    Integrable (fun z => p.eval z * star (q.eval z) *
      (↑(Real.exp (-N*‖z‖^2)) : ℂ)) := by
  simp_rw [eval_eq_sum, Polynomial.sum, star_sum, star_mul, star_pow,
    Finset.sum_mul, Finset.mul_sum]
  apply integrable_finset_sum
  intro j _
  simp_rw [Finset.sum_mul]
  apply integrable_finset_sum
  intro k _
  convert (mixed_integrable N hN j k).const_mul (p.coeff j * star (q.coeff k)) using 1
  funext z
  unfold mixed
  ring
end GinibreWall


open MeasureTheory Finset
noncomputable section
namespace GinibreWall
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
open Equiv
def permSign (s : Perm ι) : ℂ := ((Equiv.Perm.sign s : ℤ) : ℂ)

lemma sign_reindex (σ τ : Perm ι) :
    permSign σ * permSign (τ * σ⁻¹) = permSign τ := by
  calc
    _ = permSign (τ * σ⁻¹ * σ) := by
      simp only [permSign, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
      ring
    _ = _ := by simp

lemma integratedExpansion (G : Matrix ι ι ℂ) :
    (∑ σ : Perm ι, ∑ τ : Perm ι,
      (permSign σ * permSign τ) * ∏ i, G (σ i) (τ i)) =
      (Fintype.card (Perm ι) : ℂ) * G.det := by
  calc
    _ = ∑ _σ : Perm ι, G.det := ?_
    _ = _ := by simp
  
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Matrix.det_transpose G, Matrix.det_apply']
  apply Fintype.sum_equiv (Equiv.mulRight σ⁻¹)
  intro τ
  change (permSign σ * permSign τ) * (∏ i, G (σ i) (τ i)) =
    permSign (τ * σ⁻¹) * ∏ i, G i ((τ * σ⁻¹) i)
  have hs := sign_reindex σ (τ * σ⁻¹)
  have hs' : permSign σ * permSign τ = permSign (τ * σ⁻¹) := by
    rw [← sign_reindex σ τ]
    have t : permSign σ * permSign σ = 1 := by
      unfold permSign
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one]
      norm_num
    rw [← mul_assoc,t,one_mul]
  rw [hs']
  congr 1
  rw [← (σ⁻¹ : ι ≃ ι).prod_comp]
  simp [Equiv.Perm.coe_mul]

def vals (f : ι → X → ℂ) (x : ι → X) : Matrix ι ι ℂ := fun i j => f i (x j)
def gram (μ : Measure X) (f g : ι → X → ℂ) : Matrix ι ι ℂ :=
  fun i j => ∫ z, f i z * g j z ∂μ

theorem andreief (μ : Measure X) [SigmaFinite μ] (f g : ι → X → ℂ)
    (hint : ∀ i j, Integrable (fun z => f i z * g j z) μ) :
    ∫ x : ι → X, (vals f x).det * (vals g x).det ∂(Measure.pi fun _ => μ) =
      (Fintype.card (Perm ι) : ℂ) * (gram μ f g).det := by
  let H (σ τ : Perm ι) (x : ι → X) :=
    (permSign σ * permSign τ) * ∏ i, f (σ i) (x i) * g (τ i) (x i)
  have he (x : ι → X) : (vals f x).det * (vals g x).det = ∑ σ, ∑ τ, H σ τ x := by
    simp only [Matrix.det_apply', vals, H]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.prod_mul_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    unfold permSign
    ring
  have hh (σ τ : Perm ι) : Integrable (H σ τ) (Measure.pi fun _ => μ) :=
    (Integrable.fintype_prod (fun i => hint (σ i) (τ i))).const_mul _
  simp_rw [he]
  rw [integral_finset_sum univ (fun σ _ => integrable_finset_sum _ fun τ _ => hh σ τ)]
  rw [← integratedExpansion (gram μ f g)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finset_sum univ (fun τ _ => hh σ τ)]
  apply Finset.sum_congr rfl
  intro τ _
  dsimp only [H, gram]
  rw [MeasureTheory.integral_const_mul,
    integral_fintype_prod_eq_prod (fun i z => f (σ i) z * g (τ i) z)]
end GinibreWall
open Polynomial Matrix Finset
noncomputable section
namespace GinibreWall
variable {n : ℕ}
def polyVals (P : Fin n → ℂ[X]) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (P i).eval (z j)

def coefMat (P : Fin n → ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (P i).coeff j

lemma coef_lower (P : Fin n → ℂ[X]) (hdeg : ∀ i, (P i).natDegree = i)
    (hmon : ∀ i, (P i).Monic) : (coefMat P).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simpa [coefMat, hdeg i] using (hmon i).coeff_natDegree
  · intro i j hij
    change (P i).coeff j = 0
    apply coeff_eq_zero_of_natDegree_lt
    simpa [hdeg i] using hij

lemma polyVals_mul (P : Fin n → ℂ[X]) (hdeg : ∀ i, (P i).natDegree = i)
    (z : Fin n → ℂ) :
    polyVals P z = coefMat P * (Matrix.vandermonde z).transpose := by
  ext i j
  simp only [polyVals, coefMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => (P i).coeff k * z j ^ k)]
  exact Polynomial.eval_eq_sum_range' (by rw [hdeg i]; exact i.isLt) (z j)

lemma polyVals_det (P : Fin n → ℂ[X]) (hdeg : ∀ i, (P i).natDegree = i)
    (hmon : ∀ i, (P i).Monic) (z : Fin n → ℂ) :
    (polyVals P z).det = (Matrix.vandermonde z).det := by
  rw [polyVals_mul P hdeg, Matrix.det_mul, Matrix.det_transpose, coef_lower P hdeg hmon, one_mul]
end GinibreWall

open MeasureTheory Set Finset
noncomputable section
namespace GinibreWall
variable {n : ℕ}
def gaussFactor (N : ℝ) (z : ℂ) : ℂ := (Real.exp (-N*‖z‖^2/2) : ℝ)
def dens (N : ℝ) (z : Fin n → ℂ) : ℝ :=
  ‖(Matrix.vandermonde z).det‖^2 * ∏ j, Real.exp (-N * ‖z j‖^2)
def weightedVals (N : ℝ) (P : Fin n → ℂ[X]) (a : ℂ) (c : ℂ) (i : Fin n) (z : ℂ) : ℂ :=
  (P i).eval (c * (z-a)) * gaussFactor N z

lemma rawDens (N : ℝ) (P : Fin n → ℂ[X]) (hdeg : ∀ i, (P i).natDegree = i)
    (hmon : ∀ i, (P i).Monic) (a c : ℂ) (hc : ‖c‖ = 1) (z : Fin n → ℂ) :
    (dens N z : ℂ) = (vals (weightedVals N P a c) z).det *
      star ((vals (weightedVals N P a c) z).det) := by
  let z' := fun i => c*(z i-a)
  have hmat : vals (weightedVals N P a c) z =
    Matrix.of (fun i j => gaussFactor N (z j) * (polyVals P z') i j) := by
    ext i j
    simp [vals, weightedVals, polyVals, z', mul_comm]
  have hV : ‖(Matrix.vandermonde z').det‖ = ‖(Matrix.vandermonde z).det‖ := by
    simp only [Matrix.det_vandermonde, norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    have e : z' j-z' i = c*(z j-z i) := by dsimp [z']; ring
    rw [e, norm_mul, hc, one_mul]
  rw [hmat, Matrix.det_mul_row, polyVals_det P hdeg hmon, Complex.star_def, Complex.mul_conj,
    ← Complex.sq_norm, norm_mul, hV]
  unfold dens
  congr 1
  have e (j : Fin n) : ‖gaussFactor N (z j)‖^2 = Real.exp (-N * ‖z j‖^2) := by
    simp only [gaussFactor, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [norm_prod, mul_pow, ← Finset.prod_pow]
  simp_rw [e]
  ring
lemma weightedGauss_int (N : ℝ) (hN : 0 < N) (P : Fin n → ℂ[X]) (a c : ℂ)
    (i j : Fin n) : Integrable (fun z => weightedVals N P a c i z * star (weightedVals N P a c j z)) := by
  let b : ℂ[X] := Polynomial.C c * (Polynomial.X - Polynomial.C a)
  convert polyGauss_int N hN ((P i).comp b) ((P j).comp b) using 1
  funext z
  simp only [weightedVals, Polynomial.eval_comp, b, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, gaussFactor, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [show (↑(Real.exp (-N * ‖z‖ ^ 2)) : ℂ) =
      (↑(Real.exp (-N * ‖z‖ ^ 2 / 2)) : ℂ) * ↑(Real.exp (-N * ‖z‖ ^ 2 / 2)) by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring]
  ring

lemma conjugateVals (f : Fin n → ℂ → ℂ) (z : Fin n → ℂ) :
    (vals (fun i x => star (f i x)) z).det = star (vals f z).det := by
  rw [← Matrix.det_conjTranspose, ← Matrix.det_transpose]
  rfl

theorem restricted_dens_gram (N : ℝ) (hN : 0 < N)
    (P : Fin n → ℂ[X]) (hdeg : ∀ i, (P i).natDegree = i)
    (hmon : ∀ i, (P i).Monic) (a c : ℂ) (hc : ‖c‖ = 1) (S : Set ℂ) :
    (↑(∫ z in Set.pi Set.univ (fun _ : Fin n => S), dens N z) : ℂ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) *
      (gram (volume.restrict S) (weightedVals N P a c)
        (fun i z => star (weightedVals N P a c i z))).det := by
  rw [← integral_complex_ofReal]
  change (∫ z in Set.pi Set.univ (fun _ : Fin n => S), (dens N z : ℂ) ∂
      (Measure.pi fun _ : Fin n => (volume : Measure ℂ))) = _
  rw [Measure.restrict_pi_pi]
  let f := weightedVals N P a c
  simp_rw [rawDens N P hdeg hmon a c hc, ← conjugateVals]
  exact andreief (volume.restrict S) f (fun i z => star (f i z))
    (fun i j => (weightedGauss_int N hN P a c i j).restrict)

def mono (n : ℕ) (i : Fin n) : ℂ[X] := Polynomial.X^i.val
lemma denominator (N : ℝ) (hN : 0 < N) :
    (↑(∫ z : Fin n → ℂ, dens N z) : ℂ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) *
        ∏ i : Fin n, ((Real.pi * (i.val.factorial : ℝ) / N ^ (i.val+1) : ℝ) : ℂ) := by
  have e := restricted_dens_gram N hN (mono n)
    (fun i => Polynomial.natDegree_X_pow i.val) (fun _ => Polynomial.monic_X_pow _) 0 1
    (by simp) univ
  rw [Set.pi_univ, setIntegral_univ] at e
  rw [e]
  congr 1
  have hg : gram volume (weightedVals N (mono n) 0 1)
    (fun i z => star (weightedVals N (mono n) 0 1 i z)) =
      Matrix.diagonal (fun i : Fin n => ((Real.pi * (i.val.factorial : ℝ) / N ^ (i.val+1) : ℝ) : ℂ)) := by
    ext i j
    have hval (z : ℂ) : weightedVals N (mono n) 0 1 i z * star (weightedVals N (mono n) 0 1 j z) =
        mixed N i.val j.val z := by
      simp only [weightedVals, mono, Polynomial.eval_pow, Polynomial.eval_X, one_mul, sub_zero,
        gaussFactor, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, map_pow, mixed]
      rw [show (↑(Real.exp (-N * ‖z‖ ^ 2)) : ℂ) =
          (↑(Real.exp (-N * ‖z‖ ^ 2 / 2)) : ℂ) * ↑(Real.exp (-N * ‖z‖ ^ 2 / 2)) by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring]
      ring
    unfold gram
    simp_rw [hval]
    by_cases h : i = j
    · subst j
      rw [mixed_diag N hN, Matrix.diagonal_apply_eq]
    · rw [mixed_offdiag N (fun eq => h (Fin.ext eq)), Matrix.diagonal_apply_ne _ h]
  rw [Measure.restrict_univ, hg, Matrix.det_diagonal]

end GinibreWall
open MeasureTheory MeasureTheory.Measure Set
noncomputable section
namespace GinibreWall
def wall (a : ℝ) : Set ℂ := {z | a ≤ z.re}
lemma affineIci_integral (f : ℝ → ℂ) (a N : ℝ) (hN : 0 < N) :
    (∫ x in Ici a, f x) = (N:ℂ)⁻¹ * ∫ u in Ici 0, f (a+u/N) := by
  let t := fun u : ℝ => a + u/N
  have e : t '' Ici 0 = Ici a := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact le_add_of_nonneg_right (div_nonneg hu hN.le)
    · intro hx
      exact ⟨(x-a)*N, mul_nonneg (sub_nonneg.mpr hx) hN.le, by dsimp [t]; field_simp; ring⟩
  have hd : ∀ x : ℝ, HasDerivAt t N⁻¹ x := by
    intro x
    simpa only [t, div_eq_mul_inv, Pi.add_apply, id_eq, zero_add, one_mul, id] using (hasDerivAt_const x a).add ((hasDerivAt_id x).mul_const N⁻¹)
  have hinj : InjOn t (Ici 0) := by
    intro u hu v hv e
    have e' := add_left_cancel e
    exact (div_left_inj' hN.ne').mp e'
  rw [← e, integral_image_eq_integral_abs_deriv_smul measurableSet_Ici
    (fun x _ => (hd x).hasDerivWithinAt) hinj]
  simp only [abs_of_pos (inv_pos.mpr hN), Complex.real_smul, Complex.ofReal_inv, integral_const_mul]
  rfl

lemma wall_integral (F : ℂ → ℂ) (a N : ℝ) (hN : 0 < N) (hF : Integrable F) :
    (∫ z in wall a, F z) =
      (N:ℂ)⁻¹ * ∫ u in Ici 0, ∫ y : ℝ, F ((a+u/N : ℝ) + (y:ℂ)*Complex.I) := by
  let E := Complex.measurableEquivRealProd.symm
  have ep := Complex.volume_preserving_equiv_real_prod.symm
  have hpre : E ⁻¹' wall a = Ici a ×ˢ univ := by
    ext z
    simp [E, wall, Complex.measurableEquivRealProd_symm_apply]
  have trans := setIntegral_map_equiv (μ := (volume : Measure (ℝ×ℝ))) E F (wall a)
  rw [ep.map_eq, hpre] at trans
  rw [trans, volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hz : Integrable (F ∘ E) (volume : Measure (ℝ×ℝ)) :=
    (ep.integrable_comp_emb E.measurableEmbedding).2 hF
  have hzt : Integrable (fun z : ℝ×ℝ => F (E z)) ((volume.restrict (Ici a)).prod volume) := by
    have heq : ((volume : Measure ℝ).restrict (Ici a)).prod (volume : Measure ℝ) =
        (volume : Measure (ℝ×ℝ)).restrict (Ici a ×ˢ univ) := by
      rw [volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [heq]
    exact hz.restrict
  rw [integral_prod _ hzt, affineIci_integral _ a N hN]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with y
  congr 1
  change Complex.measurableEquivRealProd.symm (a+u/N,y) = _
  apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
end GinibreWall

open MeasureTheory Polynomial
noncomputable section
namespace GinibreWall
def herm : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => X * herm n - derivative (herm n)

lemma hermDer (n : ℕ) : derivative (herm (n+1)) = C (n+1 : ℝ) * herm n := by
  induction n with
  | zero => simp [herm]
  | succ n ih =>
    have step : herm (n+1) = X * herm n - derivative (herm n) := rfl
    rw [show herm (n+1+1) = X * herm (n+1) - derivative (herm (n+1)) from rfl]
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul, ih, derivative_C,
      zero_mul, zero_add]
    rw [add_sub_assoc, ← mul_assoc, mul_comm X, mul_assoc, ← mul_sub, ← step]
    rw [← one_add_mul, ← C_1, ← C_add]
    push_cast
    congr 1
    ring

def g (x : ℝ) := Real.exp (-(x^2/2))
lemma dg (x : ℝ) : HasDerivAt g (-x * g x) x := by
  have dx := (((hasDerivAt_id x).pow 2).div_const (2:ℝ)).neg.exp
  convert dx using 1
  simp only [g, Pi.neg_apply, Pi.pow_apply, id_eq]
  ring

lemma intPolyGauss (p : ℝ[X]) : Integrable (fun x => p.eval x * g x) := by
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul]
  apply integrable_finset_sum
  intro n hn
  have heq : (fun x : ℝ => p.coeff n * x^n * g x) =
      fun x => p.coeff n * (x^n * Real.exp (-((1:ℝ)/2)*x^2)) := by
    funext x
    unfold g
    ring
  rw [heq]
  apply Integrable.const_mul
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := (1:ℝ)/2) (by norm_num) (s := (n:ℝ))
      (by have := Nat.cast_nonneg (α:=ℝ) n; linarith))

def ip (p q : ℝ[X]) := ∫ x, (p*q).eval x * g x

lemma ip_succ (n : ℕ) (p : ℝ[X]) : ip (herm (n+1)) p = ip (herm n) (derivative p) := by
  let v := fun x => (herm n).eval x * g x
  let v' := fun x => -(herm (n+1)).eval x * g x
  have hv : ∀ x, HasDerivAt v (v' x) x := by
    intro x
    have T := ((herm n).hasDerivAt x).mul (dg x)
    convert T using 1
    dsimp [v', herm]
    simp only [eval_sub, eval_mul, eval_X]
    ring
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => p.eval x) (u' := fun x => (derivative p).eval x)
    (v := v) (v' := v') (fun x => p.hasDerivAt x) hv
    (by
      convert (intPolyGauss (p * herm (n+1))).neg using 1
      funext x
      simp only [Pi.mul_apply, Pi.neg_apply, v', eval_mul]
      ring)
    (by
      convert intPolyGauss (derivative p * herm n) using 1
      funext x
      simp only [Pi.mul_apply, v, eval_mul]
      ring)
    (by
      convert intPolyGauss (p * herm n) using 1
      funext x
      simp only [Pi.mul_apply, v, eval_mul]
      ring)
  have e1 : (fun x => p.eval x) * v' = -(fun x => (herm (n+1)*p).eval x * g x) := by
    funext x
    simp only [Pi.mul_apply, Pi.neg_apply, v', eval_mul]
    ring
  have e2 : (fun x => (derivative p).eval x) * v = fun x => (herm n * derivative p).eval x*g x := by
    funext x
    simp only [Pi.mul_apply, v, eval_mul]
    ring
  change (∫ x, ((fun x => p.eval x) * v') x) =
    -(∫ x, ((fun x => (derivative p).eval x) * v) x) at hi
  rw [e1, e2] at hi
  simp only [Pi.neg_apply, integral_neg] at hi
  unfold ip
  exact neg_injective hi

lemma ip_Cmul (p q : ℝ[X]) (r : ℝ) : ip p (C r * q) = r * ip p q := by
  simp only [ip, eval_mul, eval_C]
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext x
  ring

lemma ip_comm (p q : ℝ[X]) : ip p q = ip q p := by simp [ip, mul_comm]

lemma ip_zeror (p : ℝ[X]) : ip p 0 = 0 := by simp [ip]

lemma ip_herm (n k : ℕ) :
    ip (herm n) (herm k) = if n = k then (n.factorial : ℝ) * Real.sqrt (2*Real.pi) else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp only [if_true, Nat.factorial_zero, Nat.cast_one, one_mul, herm, ip, eval_one]
      have hG := integral_gaussian ((1:ℝ)/2)
      have e (x : ℝ) : g x = Real.exp (-((1:ℝ)/2)*x^2) := by unfold g; congr 1; ring
      simp_rw [e]
      simpa [mul_comm, show Real.pi / ((1:ℝ)/2) = 2*Real.pi by ring] using hG
    | succ k =>
      rw [ip_comm, ip_succ]
      simp [herm, ip_zeror]
  | succ n ih =>
    cases k with
    | zero =>
      rw [ip_succ]
      simp [herm, ip_zeror]
    | succ k =>
      rw [ip_succ, hermDer, ip_Cmul, ih]
      by_cases e : n = k
      · subst k
        simp [Nat.factorial_succ, mul_assoc]
      · simp [e]
def sN (N : ℝ) := Real.sqrt (2*N)

def pN (N : ℝ) (k : ℕ) (y : ℝ) :=
  (sN N)⁻¹ ^ k * (herm k).eval (sN N * y)

lemma pN_orthog (N : ℝ) (hN : 0 < N) (j k : ℕ) :
    ∫ y, pN N j y * pN N k y * Real.exp (-N*y^2) =
      if j = k then (sN N)⁻¹ ^ (2*k+1) * (k.factorial : ℝ) * Real.sqrt (2*Real.pi) else 0 := by
  have hs : 0 < sN N := Real.sqrt_pos.2 (by linarith)
  have hs2 : sN N ^ 2 = 2*N := Real.sq_sqrt (by linarith)
  have e (y : ℝ) : pN N j y * pN N k y * Real.exp (-N*y^2) =
      ((sN N)⁻¹ ^ j * (sN N)⁻¹ ^ k) *
        ((herm j * herm k).eval (sN N * y) * g (sN N * y)) := by
    unfold pN g
    rw [eval_mul]
    have harg : -N*y^2 = -((sN N * y)^2/2) := by rw [mul_pow, hs2]; ring
    rw [harg]
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, Measure.integral_comp_mul_left (fun x => (herm j * herm k).eval x * g x)]
  simp only [abs_of_pos (inv_pos.2 hs), smul_eq_mul]
  change ((sN N)⁻¹ ^ j * (sN N)⁻¹ ^ k) * ((sN N)⁻¹ * ip (herm j) (herm k)) = _
  rw [ip_herm]
  by_cases h : j = k
  · subst j
    simp only [if_true]
    rw [pow_succ, pow_mul, pow_two]
    ring
  · simp [h]
lemma normalization (N : ℝ) (hN : 0 < N) (k : ℕ) :
    (sN N)⁻¹ ^ (2*k+1) * (k.factorial : ℝ) * Real.sqrt (2*Real.pi) =
      Real.sqrt Real.pi * (k.factorial : ℝ) / (2^k * N^k * Real.sqrt N) := by
  have hs : 0 < sN N := Real.sqrt_pos.2 (by linarith)
  have hs2 : sN N ^ 2 = 2*N := Real.sq_sqrt (by linarith)
  rw [pow_succ, pow_mul, inv_pow, hs2, inv_pow, mul_pow]
  rw [show sN N = Real.sqrt 2 * Real.sqrt N by unfold sN; exact Real.sqrt_mul (by norm_num) N,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) Real.pi]
  field_simp
lemma herm_deg_monic (k : ℕ) : (herm k).natDegree = k ∧ (herm k).Monic := by
  induction k with
  | zero => simp [herm]
  | succ n ih =>
    have hneq : herm n ≠ 0 := ih.2.ne_zero
    have hd : (X * herm n).natDegree = n+1 := by
      rw [natDegree_mul X_ne_zero hneq, natDegree_X, ih.1, Nat.add_comm]
    have hsmall : (derivative (herm n)).natDegree < n+1 := by
      have hh := natDegree_derivative_le (herm n)
      rw [ih.1] at hh
      omega
    have hstep : herm (n+1) = X * herm n - derivative (herm n) := rfl
    have hd' : (herm (n+1)).natDegree = n+1 := by
      rw [hstep, natDegree_sub_eq_left_of_natDegree_lt (hd ▸ hsmall), hd]
    refine ⟨hd', ?_⟩
    unfold Monic
    rw [← coeff_natDegree, hd', hstep, coeff_sub,
      coeff_eq_zero_of_natDegree_lt hsmall, sub_zero, ← hd, coeff_natDegree, leadingCoeff_mul]
    simp [ih.2.leadingCoeff]

def qN (N : ℝ) (k : ℕ) : ℂ[X] :=
  C ((sN N : ℂ)⁻¹ ^ k) * ((herm k).map Complex.ofRealHom).comp (C (sN N : ℂ) * X)

lemma qN_deg_monic (N : ℝ) (hN : 0 < N) (k : ℕ) :
    (qN N k).natDegree = k ∧ (qN N k).Monic := by
  have hs : (sN N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (show 0 < 2*N by linarith)).ne'
  have hi : ((sN N : ℂ)⁻¹ ^ k) ≠ 0 := pow_ne_zero k (inv_ne_zero hs)
  let P : ℂ[X] := (herm k).map Complex.ofRealHom
  have hp : P.Monic := (herm_deg_monic k).2.map _
  have hd : P.natDegree = k := by
    change ((herm k).map Complex.ofRealHom).natDegree = _
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, (herm_deg_monic k).1]
  have ha : (C (sN N : ℂ) * X).natDegree = 1 := natDegree_C_mul_X _ hs
  unfold qN
  change (C ((sN N : ℂ)⁻¹ ^ k) * P.comp (C (sN N : ℂ) * X)).natDegree = k ∧ _
  constructor
  · rw [natDegree_C_mul hi, natDegree_comp, ha, hd, mul_one]
  · unfold Monic
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (ha ▸ one_ne_zero), hp.leadingCoeff,
      hd, leadingCoeff_C_mul_X, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hs)]

lemma eval_qN_real (N : ℝ) (k : ℕ) (y : ℝ) :
    (qN N k).eval (y:ℂ) = (pN N k y : ℂ) := by
  simp only [qN, pN, eval_mul, eval_C, eval_comp, eval_X, eval_map, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_inv]
  congr 1
  rw [← Complex.ofReal_mul]
  exact eval₂_at_apply Complex.ofRealHom _
lemma qN_derivative (N : ℝ) (hN : 0 < N) (k : ℕ) :
    derivative (qN N (k+1)) = C (k+1 : ℂ) * qN N k := by
  have hs : (sN N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (show 0 < 2*N by linarith)).ne'
  unfold qN
  rw [derivative_C_mul, derivative_comp, derivative_map, hermDer, Polynomial.map_mul,
    Polynomial.map_C, mul_comp, C_comp, derivative_C_mul, derivative_X, mul_one]
  rw [pow_succ]
  have hc : (((sN N : ℂ)⁻¹ ^ k) * (sN N : ℂ)⁻¹) * sN N =
      (sN N : ℂ)⁻¹ ^ k := by field_simp
  have hcc := congrArg (C : ℂ → ℂ[X]) hc
  simp only [C_mul] at hcc
  calc
    _ = C (k+1 : ℂ) * (C ((sN N : ℂ)⁻¹ ^ k * (sN N : ℂ)⁻¹) * C (sN N : ℂ) *
      ((herm k).map Complex.ofRealHom).comp (C (sN N : ℂ) * X)) := by simp only [Complex.ofRealHom_eq_coe]; push_cast; ring
    _ = _ := by rw [C_mul, hcc]

lemma qN_iter (N : ℝ) (hN : 0 < N) (m k : ℕ) (hm : m ≤ k) :
    (derivative^[m]) (qN N k) =
      C ((k.descFactorial m : ℕ) : ℂ) * qN N (k-m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, qN_derivative N hN]
      have he (r : ℂ) (p : ℂ[X]) (l : ℕ) :
          derivative^[l] (C r * p) = C r * derivative^[l] p := by
        induction l with
        | zero => rfl
        | succ l ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_C_mul]
      rw [he, ih k (by omega), ← mul_assoc, ← C_mul]
      rw [Nat.succ_descFactorial_succ]
      push_cast
      rfl

lemma qN_taylor (N : ℝ) (hN : 0 < N) (k : ℕ) (r s : ℂ) :
    (qN N k).eval (s+r) =
      ∑ m ∈ Finset.range (k+1), ((k.choose m : ℕ) : ℂ) * (qN N (k-m)).eval r * s^m := by
  rw [← Polynomial.taylor_eval]
  rw [Polynomial.eval_eq_sum_range' (show (taylor r (qN N k)).natDegree < k+1 by
    rw [natDegree_taylor, (qN_deg_monic N hN k).1]; omega)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.taylor_coeff]
  congr 1
  have h := congrFun (@Polynomial.factorial_smul_hasseDeriv ℂ _ m) (qN N k)
  have he := congrArg (fun p : ℂ[X] => p.eval r) h
  have hm' : m ≤ k := by simpa [Finset.mem_range] using (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  dsimp only at he
  rw [qN_iter N hN m k hm', eval_mul, eval_C,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at he
  have hd : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  apply mul_left_cancel₀ hd
  simpa [LinearMap.smul_apply, nsmul_eq_mul, mul_assoc] using he

end GinibreWall

open Finset
open scoped BigOperators
noncomputable section
namespace GinibreWall

def wallNorm (n : ℝ) (k : ℕ) := Real.sqrt Real.pi * k.factorial /
  ((2:ℝ)^k * n^k * Real.sqrt n)
def fullNorm (n : ℝ) (k : ℕ) := Real.pi * k.factorial / n^(k+1)
def wallR (n a : ℝ) (k : ℕ) := (Real.exp (-n*a^2) / n) * wallNorm n k / fullNorm n k

lemma wallR_formula (n a : ℝ) (hn : 0 < n) (k : ℕ) :
    wallR n a k = Real.exp (-n*a^2) / ((2:ℝ)^k * Real.sqrt n * Real.sqrt Real.pi) := by
  unfold wallR wallNorm fullNorm
  have hπ := Real.sq_sqrt Real.pi_pos.le
  have hpos := Real.sqrt_pos.2 Real.pi_pos
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [pow_succ]
  field_simp [hn.ne',hk,hpos.ne', (Real.sqrt_pos.2 hn).ne']
  rw [hπ, pow_succ]
  ring

lemma wallR_log (n a : ℝ) (hn : 0 < n) (k : ℕ) :
    Real.log (wallR n a k) = -n*a^2 - k * Real.log 2 - (Real.log n)/2 - (Real.log Real.pi)/2 := by
  rw [wallR_formula n a hn k, Real.log_div (Real.exp_pos _).ne',
    Real.log_mul, Real.log_mul, Real.log_exp, Real.log_pow, Real.log_sqrt hn.le,
    Real.log_sqrt Real.pi_pos.le]
  · ring
  all_goals positivity

theorem wall_prefactor (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (∏ k ∈ range n, wallR n a k) =
      Real.exp (-(n:ℝ)^2*(a^2+Real.log 2 / 2)) *
        (n:ℝ)^(-(n:ℝ)/2) * (2/Real.pi)^((n:ℝ)/2) := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hp k : 0 < wallR n a k := by rw [wallR_formula n a hnr]; positivity
  have he : (∏ k ∈ range n, wallR n a k) = ∏ k ∈ range n, Real.exp (Real.log (wallR n a k)) := by
    apply prod_congr rfl
    intro k _
    exact (Real.exp_log (hp k)).symm
  rw [he, ← Real.exp_sum]
  simp_rw [wallR_log _ _ hnr]
  rw [Real.rpow_def_of_pos hnr, Real.rpow_def_of_pos (by positivity : 0 < 2/Real.pi),
    ← Real.exp_add, ← Real.exp_add, Real.log_div two_ne_zero Real.pi_pos.ne']
  congr 1
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
  have hs : (∑ i ∈ range n, (i:ℝ)) * 2 = (n:ℝ)*((n:ℝ)-1) := by
    have e := congrArg (fun x : ℕ => (x : ℝ)) (sum_range_id_mul_two n)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at e
    exact e
  nlinarith only [congrArg (fun x : ℝ => x * Real.log 2) hs]
end GinibreWall

open MeasureTheory Set
noncomputable section
namespace GinibreWall
def shiftedMode (N : ℝ) (k : ℕ) (u y : ℝ) : ℂ :=
  (qN N k).eval ((y:ℂ)-(u/N:ℝ)*Complex.I) * gaussFactor N (y:ℂ) /
    (Real.sqrt (wallNorm N k) : ℂ)

def wallGramValues (n : ℕ) (N a : ℝ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  ∫ u in Ici 0, ((Real.exp (-2*a*u-u^2/N):ℝ):ℂ) *
    ∫ y : ℝ, shiftedMode N i.val u y * star (shiftedMode N j.val u y)

lemma wallNorm_pos (N : ℝ) (hN : 0 < N) (k : ℕ) : 0 < wallNorm N k := by
  unfold wallNorm
  have h : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  positivity

lemma wallEntry (n : ℕ) (N a : ℝ) (hN : 0 < N) (i j : Fin n) :
    gram (volume.restrict (wall a)) (weightedVals N (fun i : Fin n => qN N i.val) a (-Complex.I))
      (fun j z => star (weightedVals N (fun i : Fin n => qN N i.val) a (-Complex.I) j z)) i j =
    ((Real.exp (-N*a^2) / N * Real.sqrt (wallNorm N i.val) *
      Real.sqrt (wallNorm N j.val):ℝ):ℂ) * wallGramValues n N a i j := by
  unfold gram
  rw [wall_integral _ a N hN (weightedGauss_int N hN _ _ _ _ _)]
  have hg (u y : ℝ) : ‖((a+u/N:ℝ):ℂ) + (y:ℂ)*Complex.I‖^2 = (a+u/N)^2+y^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hz (u y : ℝ) : (-Complex.I) * (((a+u/N:ℝ):ℂ) + (y:ℂ)*Complex.I - (a:ℂ)) =
      (y:ℂ)-(u/N:ℝ)*Complex.I := by
    push_cast
    linear_combination (-(y:ℂ)) * Complex.I_sq
  have hF (u y : ℝ) :
     weightedVals N (fun i : Fin n => qN N i.val) a (-Complex.I) i (((a+u/N:ℝ):ℂ)+(y:ℂ)*Complex.I) *
       star (weightedVals N (fun i : Fin n => qN N i.val) a (-Complex.I) j (((a+u/N:ℝ):ℂ)+(y:ℂ)*Complex.I)) =
     ((Real.exp (-N*a^2) * Real.sqrt (wallNorm N i.val) * Real.sqrt (wallNorm N j.val):ℝ):ℂ) *
       (((Real.exp (-2*a*u-u^2/N):ℝ):ℂ) *
         (shiftedMode N i.val u y * star (shiftedMode N j.val u y))) := by
    simp only [weightedVals, shiftedMode, hz, gaussFactor, hg, StarMul.star_mul, Complex.star_def,
      Complex.conj_ofReal, map_div₀, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hgexp :
        Real.exp (-N * ((a+u/N)^2+y^2) / 2) *
        Real.exp (-N * ((a+u/N)^2+y^2) / 2) =
        Real.exp (-N*a^2) * Real.exp (-2*a*u-u^2/N) *
          (Real.exp (-N*y^2/2) * Real.exp (-N*y^2/2)) := by
      simp_rw [← Real.exp_add]
      congr 1
      field_simp [hN.ne']
      ring
    have hi := (Real.sqrt_pos.2 (wallNorm_pos N hN i.val)).ne'
    have hj := (Real.sqrt_pos.2 (wallNorm_pos N hN j.val)).ne'
    simp only [Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    have eg := congrArg (fun x : ℝ => (x:ℂ)) hgexp
    simp only [Complex.ofReal_mul] at eg
    set B : ℂ := ↑(Real.exp (-N * ((a + u / N)^2+y^2) / 2))
    set L : ℂ := ↑(Real.exp (-N*a^2))
    set Cc : ℂ := ↑(Real.exp (-2*a*u-u^2/N))
    set Dd : ℂ := ↑(Real.exp (-N*y^2/2))
    set X : ℂ := (qN N i.val).eval ((y:ℂ)-(u/N:ℝ)*Complex.I)
    set Y : ℂ := (starRingEnd ℂ) ((qN N j.val).eval ((y:ℂ)-(u/N:ℝ)*Complex.I))
    have hci : (↑(Real.sqrt (wallNorm N i.val)):ℂ) ≠ 0 := by exact_mod_cast hi
    have hcj : (↑(Real.sqrt (wallNorm N j.val)):ℂ) ≠ 0 := by exact_mod_cast hj
    field_simp [hci,hcj]
    linear_combination (X * Y) * eg
  simp_rw [hF, integral_const_mul]
  unfold wallGramValues
  push_cast
  ring

open Finset in
theorem ginibre_wall_probability_values (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (↑((∫ z in Set.pi Set.univ (fun _ : Fin n => wall a), dens n z) /
      (∫ z : Fin n → ℂ, dens n z)) : ℂ) =
      ((Real.exp (-(n:ℝ)^2*(a^2+Real.log 2 / 2)) *
        (n:ℝ)^(-(n:ℝ)/2) * (2/Real.pi)^((n:ℝ)/2) : ℝ) : ℂ) *
      (wallGramValues n n a).det := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  let q : Fin n → ℂ[X] := fun i => qN n i.val
  have hc : ‖-Complex.I‖ = 1 := by simp
  have htop := restricted_dens_gram (n:ℝ) hnr q
    (fun i => (qN_deg_monic n hnr i.val).1) (fun i => (qN_deg_monic n hnr i.val).2)
    (a:ℂ) (-Complex.I) hc (wall a)
  rw [Complex.ofReal_div, htop, denominator n hnr]
  let A := wallGramValues n n a
  let d := fun i : Fin n => (Real.sqrt (wallNorm n i.val) : ℂ)
  let c : ℂ := (Real.exp (-(n:ℝ)*a^2) / n : ℝ)
  have he : gram (volume.restrict (wall a)) (weightedVals n q a (-Complex.I))
    (fun j z => star (weightedVals n q a (-Complex.I) j z)) =
      c • Matrix.of (fun i j => d i * (d j * A i j)) := by
    ext i j
    change _ = c * (d i * (d j * A i j))
    rw [wallEntry n n a hnr i j]
    dsimp [c,d,A]
    push_cast
    ring
  have hcol : (Matrix.of fun i j => d j * A i j).det = (∏ i, d i) * A.det := Matrix.det_mul_row d A
  change (Matrix.det fun i j => d j * A i j) = _ at hcol
  rw [he, Matrix.det_smul, Matrix.det_mul_column, hcol, Fintype.card_fin]
  have hsq (i : Fin n) : d i ^ 2 = (wallNorm n i.val:ℂ) := by
    change (↑(Real.sqrt (wallNorm n i.val)):ℂ)^2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (wallNorm_pos n hnr _).le]
  have hcard : (Fintype.card (Equiv.Perm (Fin n)):ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnorm (i : Fin n) : ((↑(i.val.factorial) : ℝ) * Real.pi / (n:ℝ)^(i.val+1)) ≠ 0 := by
    have hfac : (0:ℝ) < i.val.factorial := by exact_mod_cast Nat.factorial_pos i.val
    positivity
  have hprod := congrArg (fun x : ℝ => (x:ℂ)) (wall_prefactor n hn a)
  simp only [Complex.ofReal_prod] at hprod
  rw [← hprod]
  have hden :
      (∏ i : Fin n, ((Real.pi * (i.val.factorial : ℝ) / (n:ℝ) ^ (i.val+1):ℝ):ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro i _
    exact_mod_cast (by simpa [mul_comm] using hnorm i)
  have hprodR : (∏ k ∈ range n, (wallR n a k : ℂ)) =
      c^n * (∏ i, d i) * (∏ i, d i) /
        (∏ i : Fin n, ((Real.pi * (i.val.factorial : ℝ) / (n:ℝ) ^ (i.val+1):ℝ):ℂ)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp only [wallR, Complex.ofReal_div, Complex.ofReal_mul, fullNorm, Complex.ofReal_pow]
    rw [prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    simp only [c, Complex.ofReal_div]
    simp_rw [← hsq, Finset.prod_pow, pow_two]
    ring
  rw [hprodR]
  field_simp
  ring

end GinibreWall
open Polynomial
noncomputable section
namespace GinibreWall

def normMode (N : ℝ) (k : ℕ) : ℂ[X] :=
  C ((Real.sqrt (wallNorm N k) : ℂ)⁻¹) * qN N k

def normalFactor (N : ℝ) (k : ℕ) : ℂ := (Real.sqrt (wallNorm N k) : ℂ)

lemma normalFactor_ne (N : ℝ) (hN : 0 < N) (k : ℕ) : normalFactor N k ≠ 0 := by
  unfold normalFactor
  exact_mod_cast (Real.sqrt_pos.2 (wallNorm_pos N hN k)).ne'

lemma norm_ratio (N : ℝ) (hN : 0 < N) (k : ℕ) :
    wallNorm N (k+1) = ((k+1:ℝ)/(2*N)) * wallNorm N k := by
  unfold wallNorm
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, pow_succ]
  field_simp [(Real.sqrt_pos.2 hN).ne', hN.ne']

lemma ladder_scalar (N : ℝ) (hN : 0 < N) (k : ℕ) :
    (k+1:ℂ) * (normalFactor N (k+1))⁻¹ =
      (N:ℂ) * (Real.sqrt (2*(k+1:ℝ)/N) : ℂ) * (normalFactor N k)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add]
  unfold normalFactor
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_inj]
  rw [norm_ratio N hN, Real.sqrt_mul (by positivity : 0 ≤ (k+1:ℝ)/(2*N))]
  have hh : 0 < Real.sqrt ((k+1:ℝ)/(2*N)) := Real.sqrt_pos.2 (by positivity)
  have hp : 0 < Real.sqrt (wallNorm N k) := Real.sqrt_pos.2 (wallNorm_pos N hN k)
  have hs : Real.sqrt (2*(k+1:ℝ)/N) * Real.sqrt ((k+1:ℝ)/(2*N)) = (k+1:ℝ)/N := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*(k+1:ℝ)/N)]
    rw [show 2*(k+1:ℝ)/N * ((k+1:ℝ)/(2*N)) = ((k+1:ℝ)/N)^2 by field_simp]
    rw [Real.sqrt_sq (by positivity)]
  have hs2 : N * (Real.sqrt (2*(k+1:ℝ)/N) * Real.sqrt ((k+1:ℝ)/(2*N))) = k+1 := by
    rw [hs]
    field_simp
  have hquot : ((k+1:ℝ) / Real.sqrt ((k+1:ℝ)/(2*N))) = N * Real.sqrt (2*(k+1:ℝ)/N) :=
    (div_eq_iff hh.ne').2 (by rw [mul_assoc, hs2])
  calc
    _ = ((k+1:ℝ) / Real.sqrt ((k+1:ℝ)/(2*N))) * (Real.sqrt (wallNorm N k))⁻¹ := by
      field_simp [hh.ne', hp.ne']
    _ = _ := by rw [hquot]

lemma normMode_deriv (N : ℝ) (hN : 0 < N) (k : ℕ) :
    derivative (normMode N (k+1)) =
      C ((N:ℂ) * (Real.sqrt (2*(k+1:ℝ)/N) : ℂ)) * normMode N k := by
  unfold normMode
  rw [derivative_C_mul, qN_derivative N hN, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
  change C ((normalFactor N (k+1))⁻¹ * (k+1:ℂ)) * qN N k =
    C ((N:ℂ) * (Real.sqrt (2*(k+1:ℝ)/N) : ℂ) * (normalFactor N k)⁻¹) * qN N k
  rw [mul_comm ((normalFactor N (k+1))⁻¹), ladder_scalar N hN k]

def Dpoly (N : ℝ) (p : ℂ[X]) := C ((N:ℂ)⁻¹) * derivative p

lemma Dpoly_mode (N : ℝ) (hN : 0 < N) (k : ℕ) :
    Dpoly N (normMode N (k+1)) =
      C (Real.sqrt (2*(k+1:ℝ)/N) : ℂ) * normMode N k := by
  unfold Dpoly
  rw [normMode_deriv N hN, ← mul_assoc, ← C_mul, ← mul_assoc, inv_mul_cancel₀]
  · simp
  · exact_mod_cast hN.ne'

lemma Dpoly_iter (N : ℝ) (m : ℕ) (p : ℂ[X]) :
    (Dpoly N)^[m] p = C (((N:ℂ)⁻¹)^m) * derivative^[m] p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold Dpoly
    rw [derivative_C_mul, ← mul_assoc, ← C_mul, ← pow_succ']

def Tpoly (n : ℕ) (N u : ℝ) (p : ℂ[X]) : ℂ[X] :=
  ∑ m ∈ Finset.range n, C (((-(u:ℂ)*Complex.I)^m) / (m.factorial : ℂ)) * (Dpoly N)^[m] p

lemma Tpoly_eval (n : ℕ) (N u : ℝ) (_hN : 0 < N) (p : ℂ[X]) (hp : p.natDegree < n) (y : ℂ) :
    (Tpoly n N u p).eval y = p.eval ((-(u/N:ℝ)*Complex.I) + y) := by
  rw [← taylor_eval]
  unfold Tpoly
  simp only [eval_finset_sum]
  rw [eval_eq_sum_range' (by rwa [natDegree_taylor] : (taylor y p).natDegree < n)]
  apply Finset.sum_congr rfl
  intro m _
  rw [Dpoly_iter, eval_mul, eval_C, eval_mul, eval_C, taylor_coeff]
  have h := congrFun (@Polynomial.factorial_smul_hasseDeriv ℂ _ m) p
  have he := congrArg (fun p : ℂ[X] => p.eval y) h
  have hs : (m.factorial:ℂ) * ((hasseDeriv m p).eval y) = (derivative^[m] p).eval y := by
    simpa [LinearMap.smul_apply, nsmul_eq_mul] using he
  rw [← hs]
  have hd : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  push_cast
  have e : -(↑u / (↑N:ℂ)) * Complex.I = (-↑u * Complex.I) * (↑N)⁻¹ := by
    rw [div_eq_mul_inv]; ring
  rw [e, mul_pow]
  field_simp
  ring

lemma Dpoly_nilpotent (N : ℝ) (m : ℕ) (p : ℂ[X]) (hp : p.natDegree < m) :
    (Dpoly N)^[m] p = 0 := by
  rw [Dpoly_iter, iterate_derivative_eq_zero hp, mul_zero]

lemma normMode_degree (N : ℝ) (hN : 0 < N) (k : ℕ) :
    (normMode N k).natDegree = k := by
  change (C (normalFactor N k)⁻¹ * qN N k).natDegree = k
  rw [natDegree_C_mul (inv_ne_zero (normalFactor_ne N hN k)), (qN_deg_monic N hN k).1]

lemma shiftedMode_exp (n k : ℕ) (N u y : ℝ) (hN : 0 < N) (hk : k < n) :
    shiftedMode N k u y = (Tpoly n N u (normMode N k)).eval (y:ℂ) *
      gaussFactor N (y:ℂ) := by
  have hd : (normMode N k).natDegree < n := by rw [normMode_degree N hN k]; exact hk
  rw [Tpoly_eval n N u hN _ hd]
  unfold shiftedMode normMode
  rw [eval_mul, eval_C]
  have e : -(u/N:ℝ) * Complex.I + (y:ℂ) = (y:ℂ) - (u/N:ℝ)*Complex.I := by ring
  rw [e]
  ring

lemma normalizedMode_orthogonal (N : ℝ) (hN : 0 < N) (i j : ℕ) :
    ∫ y : ℝ, star ((normMode N i).eval (y:ℂ) * gaussFactor N (y:ℂ)) *
      ((normMode N j).eval (y:ℂ) * gaussFactor N (y:ℂ)) =
      if i=j then 1 else 0 := by
  have h (y : ℝ) :
      (normMode N i).eval (y:ℂ) * gaussFactor N (y:ℂ) =
       ((pN N i y / Real.sqrt (wallNorm N i) * Real.exp (-N*y^2/2) : ℝ) : ℂ) := by
    unfold normMode gaussFactor
    rw [eval_mul, eval_C, eval_qN_real]
    simp only [Complex.norm_real, Real.norm_eq_abs,sq_abs, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  have h' (y : ℝ) :
      (normMode N j).eval (y:ℂ) * gaussFactor N (y:ℂ) =
       ((pN N j y / Real.sqrt (wallNorm N j) * Real.exp (-N*y^2/2) : ℝ) : ℂ) := by
    unfold normMode gaussFactor
    rw [eval_mul, eval_C, eval_qN_real]
    simp only [Complex.norm_real, Real.norm_eq_abs,sq_abs, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  simp_rw [h, h', Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  have e (y : ℝ) :
      pN N i y / Real.sqrt (wallNorm N i) * Real.exp (-N*y^2/2) *
        (pN N j y / Real.sqrt (wallNorm N j) * Real.exp (-N*y^2/2)) =
      (Real.sqrt (wallNorm N i)*Real.sqrt (wallNorm N j))⁻¹ *
        (pN N i y * pN N j y * Real.exp (-N*y^2)) := by
    rw [show Real.exp (-N*y^2) = Real.exp (-N*y^2/2) * Real.exp (-N*y^2/2) by
      rw [← Real.exp_add]; congr 1; ring]
    rw [_root_.mul_inv_rev]
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, pN_orthog N hN]
  by_cases he : i = j
  · subst j
    simp only [if_true]
    rw [normalization N hN, ← wallNorm, ← sq, Real.sq_sqrt (wallNorm_pos N hN i).le,
      inv_mul_cancel₀ (wallNorm_pos N hN i).ne', Complex.ofReal_one]
  · simp [he]

def wallGramExp (n : ℕ) (N a : ℝ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  ∫ u in Ici 0, ((Real.exp (-2*a*u-u^2/N):ℝ):ℂ) *
    ∫ y : ℝ,
      star ((Tpoly n N u (normMode N i.val)).eval (y:ℂ) * gaussFactor N (y:ℂ)) *
           ((Tpoly n N u (normMode N j.val)).eval (y:ℂ) * gaussFactor N (y:ℂ))

lemma wallGram_transpose (n : ℕ) (N a : ℝ) (hN : 0 < N) :
    (wallGramExp n N a).transpose = wallGramValues n N a := by
  ext i j
  unfold wallGramExp wallGramValues
  simp only [Matrix.transpose_apply]
  apply integral_congr_ae
  filter_upwards with u
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [← shiftedMode_exp n j.val N u y hN j.isLt,
    ← shiftedMode_exp n i.val N u y hN i.isLt, mul_comm]

theorem ginibre_wall_probability (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (↑((∫ z in Set.pi Set.univ (fun _ : Fin n => wall a), dens n z) /
      (∫ z : Fin n → ℂ, dens n z)) : ℂ) =
      ((Real.exp (-(n:ℝ)^2*(a^2+Real.log 2 / 2)) *
        (n:ℝ)^(-(n:ℝ)/2) * (2/Real.pi)^((n:ℝ)/2) : ℝ) : ℂ) *
      (wallGramExp n n a).det := by
  rw [ginibre_wall_probability_values n hn a,
    ← wallGram_transpose n n a (by exact_mod_cast hn), Matrix.det_transpose]

end GinibreWall
