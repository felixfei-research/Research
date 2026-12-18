import GinibreBulkMicroscopicLaplace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section

def edgeDen (n : ℕ) : ℝ := (bulkN n) ^ (2/3:ℝ)
def edgeScale (n : ℕ) : ℝ := (bulkN n) / edgeDen n
def edgeWeight (n : ℕ) : ℝ := (bulkN n) / (edgeDen n)^2
def edgeY (n : ℕ) (v : ℝ) : ℝ := Real.sqrt 2 + v / edgeDen n

lemma edgeDen_pos (n : ℕ) : 0 < edgeDen n := Real.rpow_pos_of_pos (bulkN_pos n) _
lemma edgeScale_pos (n : ℕ) : 0 < edgeScale n := div_pos (bulkN_pos n) (edgeDen_pos n)
lemma edgeWeight_pos (n : ℕ) : 0 < edgeWeight n := div_pos (bulkN_pos n) (sq_pos_of_pos (edgeDen_pos n))

theorem bulkChart_eq_edgeY (n : ℕ) (v : ℝ) :
    bulkChart (bulkN n) (Real.sqrt 2) (edgeScale n * v) = edgeY n v := by
  unfold bulkChart edgeScale edgeY
  field_simp [(edgeDen_pos n).ne',(bulkN_pos n).ne']

def edgePhysicalBasis (n : ℕ) : HilbertBasis ℕ ℂ BulkL2 :=
  HilbertBasis.ofRepr ((bulkTranslateEquiv (edgeDen n * Real.sqrt 2)).symm.trans
    (bulkHermiteBasis (edgeWeight n) (edgeWeight_pos n)).repr)

def edgeHermiteMode (n : ℕ) (k : ℕ) (v : ℝ) : ℂ :=
  bulkHermiteValue (edgeWeight n) k (v + edgeDen n * Real.sqrt 2)

theorem edgePhysicalBasis_ae (n k : ℕ) :
    edgePhysicalBasis n k =ᵐ[volume] edgeHermiteMode n k := by
  let m := edgeWeight n
  let t := edgeDen n * Real.sqrt 2
  have hb : bulkHermiteBasis m (edgeWeight_pos n) k = bulkHermiteVector m (edgeWeight_pos n) k := by
    unfold bulkHermiteBasis
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have h := (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
    (bulkHermiteValue_memLp m (edgeWeight_pos n) k).coeFn_toLp
  change bulkTranslate t (bulkHermiteBasis m (edgeWeight_pos n) k) =ᵐ[volume] _
  rw [hb]
  exact (bulkTranslate_ae _ _).trans h

theorem edgeHermiteMode_normalization (n k : ℕ) (v : ℝ) :
    edgeHermiteMode n k v =
      ((Real.sqrt (edgeDen n))⁻¹ : ℝ) * bulkHermiteValue (bulkN n) k (edgeY n v) := by
  let N := bulkN n
  let D := edgeDen n
  have hN := bulkN_pos n
  have hD := edgeDen_pos n
  have hW := edgeWeight_pos n
  have hN2 : 0 < N := hN
  have hD2 : 0 < D := hD
  have hw : edgeWeight n = N / D^2 := rfl
  have hs : sN (edgeWeight n) = sN N / D := by
    unfold sN
    have ha := Real.sqrt_nonneg (2 * edgeWeight n)
    have hb : 0 ≤ √(2*N) / D := by positivity
    have hh : (√(2*edgeWeight n))^2 = (√(2*N)/D)^2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hw]
      ring
    nlinarith
  have hn : √(wallNorm (edgeWeight n) k) = D^k * √D * √(wallNorm N k) := by
    have hp : 0 ≤ D^k * √D * √(wallNorm N k) := by positivity
    have hs : (√(wallNorm (edgeWeight n) k))^2 = (D^k * √D * √(wallNorm N k))^2 := by
      rw [Real.sq_sqrt (wallNorm_pos _ hW _).le, mul_pow, mul_pow,
        Real.sq_sqrt hD.le, Real.sq_sqrt (wallNorm_pos _ hN _).le]
      have hsq : √(edgeWeight n) = √N / D := by
        rw [hw, Real.sqrt_div hN.le, Real.sqrt_sq hD.le]
      unfold wallNorm
      rw [hsq, hw, div_pow, pow_right_comm D 2 k]
      field_simp [hD.ne', hN.ne', (Real.sqrt_pos.2 hN).ne']
      dsimp [N,D]
      ring
    nlinarith [Real.sqrt_nonneg (wallNorm (edgeWeight n) k)]
  have hv : v + D * Real.sqrt 2 = D * edgeY n v := by
    unfold edgeY
    change v + D * Real.sqrt 2 = D * (Real.sqrt 2 + v/D)
    field_simp [hD.ne']
    ring
  unfold edgeHermiteMode bulkHermiteValue pN bulkGaussian
  rw [hn, hs, hv]
  have harg : sN N / D * (D*edgeY n v) = sN N * edgeY n v := by
    field_simp [hD.ne']
  rw [harg]
  have he : -edgeWeight n * (D*edgeY n v)^2 / 2 = -N*(edgeY n v)^2/2 := by
    rw [hw]
    field_simp [hD.ne'] <;> ring
  rw [he, inv_div, div_pow]
  push_cast
  have hS : sN N ≠ 0 := (Real.sqrt_pos.2 (by positivity : 0 < 2*N)).ne'
  dsimp [N,D] at hS ⊢
  field_simp [hS, hD.ne', (Real.sqrt_pos.2 hD).ne',
    (Real.sqrt_pos.2 (wallNorm_pos _ hN _)).ne']
  <;> ring_nf
  have hSc : (sN (bulkN n) : ℂ) ≠ 0 := by exact_mod_cast hS
  have hi : (sN (bulkN n) : ℂ)^k * ((sN (bulkN n) : ℂ)⁻¹)^k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hSc, one_pow]
  linear_combination -((Polynomial.eval (sN (bulkN n) * edgeY n v) (herm k) : ℝ) : ℂ) * hi

#print axioms edgeHermiteMode_normalization
end
end GinibreWall
