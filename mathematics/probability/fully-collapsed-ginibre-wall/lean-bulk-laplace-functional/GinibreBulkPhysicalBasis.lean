import GinibreBulkOscillator
import GinibreBulkHermiteBasis

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace GinibreWall

noncomputable def bulkTranslate (t : ℝ) : BulkL2 →ₗᵢ[ℂ] BulkL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x + t) (measurePreserving_add_right volume t)

lemma bulkTranslate_ae (t : ℝ) (f : BulkL2) :
    bulkTranslate t f =ᵐ[volume] (fun x => f (x+t)) :=
  Lp.coeFn_compMeasurePreserving _ _

lemma bulkTranslate_surj (t : ℝ) : Function.Surjective (bulkTranslate t) := by
  intro f
  refine ⟨bulkTranslate (-t) f, ?_⟩
  apply Lp.ext
  have h := (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
    (bulkTranslate_ae (-t) f)
  filter_upwards [bulkTranslate_ae t (bulkTranslate (-t) f), h] with x hx hy
  rw [hx]
  change bulkTranslate (-t) f (x+t) = f ((x+t)+(-t)) at hy
  rw [hy]
  simp

noncomputable def bulkTranslateEquiv (t : ℝ) : BulkL2 ≃ₗᵢ[ℂ] BulkL2 :=
  LinearIsometryEquiv.ofSurjective (bulkTranslate t) (bulkTranslate_surj t)

noncomputable def bulkPhysicalBasis (N : ℝ) (hN : 0 < N) (y₀ : ℝ) : HilbertBasis ℕ ℂ BulkL2 :=
  HilbertBasis.ofRepr ((bulkTranslateEquiv (N*y₀)).symm.trans
    (bulkHermiteBasis N⁻¹ (inv_pos.mpr hN)).repr)

noncomputable def bulkPhysicalValue (N y₀ : ℝ) (k : ℕ) (v : ℝ) : ℂ :=
  bulkHermiteValue N⁻¹ k (v + N*y₀)

theorem bulkPhysicalBasis_ae (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) :
    bulkPhysicalBasis N hN y₀ k =ᵐ[volume] bulkPhysicalValue N y₀ k := by
  have hb : bulkHermiteBasis N⁻¹ (inv_pos.mpr hN) k = bulkHermiteVector N⁻¹ (inv_pos.mpr hN) k := by
    unfold bulkHermiteBasis
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hV := (bulkHermiteValue_memLp N⁻¹ (inv_pos.mpr hN) k).coeFn_toLp
  have h := (measurePreserving_add_right (volume : Measure ℝ) (N*y₀)).quasiMeasurePreserving.ae hV
  have hz : bulkPhysicalBasis N hN y₀ k = bulkTranslate (N*y₀) (bulkHermiteBasis N⁻¹ (inv_pos.mpr hN) k) := rfl
  rw [hz, hb]
  exact (bulkTranslate_ae _ _).trans h

lemma bulk_sN_inv (N : ℝ) (hN : 0 < N) : sN N⁻¹ = sN N / N := by
  have ha : 0 ≤ sN N⁻¹ := Real.sqrt_nonneg _
  have hb : 0 ≤ sN N / N := div_nonneg (Real.sqrt_nonneg _) hN.le
  have hh : (sN N⁻¹)^2 = (sN N / N)^2 := by
    unfold sN
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  nlinarith

theorem bulkPhysicalValue_normalization (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) (v : ℝ) :
    bulkPhysicalValue N y₀ k v =
      ((Real.sqrt N)⁻¹ : ℝ) * bulkHermiteValue N k (bulkChart N y₀ v) := by
  have hh : Real.sqrt (wallNorm N⁻¹ k) =
      N^k * Real.sqrt N * Real.sqrt (wallNorm N k) := by
    have hpos : 0 ≤ N^k * Real.sqrt N * Real.sqrt (wallNorm N k) := by positivity
    have h2 : (Real.sqrt (wallNorm N⁻¹ k))^2 =
        (N^k * Real.sqrt N * Real.sqrt (wallNorm N k))^2 := by
      rw [Real.sq_sqrt (wallNorm_pos _ (inv_pos.mpr hN) _).le, mul_pow, mul_pow,
        Real.sq_sqrt hN.le, Real.sq_sqrt (wallNorm_pos _ hN _).le]
      unfold wallNorm
      rw [Real.sqrt_inv, inv_pow]
      field_simp [(Real.sqrt_pos.2 hN).ne', pow_ne_zero k hN.ne']
      exact Real.sq_sqrt hN.le
    nlinarith [Real.sqrt_nonneg (wallNorm N⁻¹ k)]
  have hv : v + N*y₀ = N * bulkChart N y₀ v := by
    unfold bulkChart
    field_simp
    ring
  unfold bulkPhysicalValue bulkHermiteValue pN bulkGaussian
  rw [hh, bulk_sN_inv N hN, hv]
  have hc : (sN N / N) * (N * bulkChart N y₀ v) = sN N * bulkChart N y₀ v := by
    field_simp
  have hx : -N⁻¹ * (N * bulkChart N y₀ v)^2 / 2 =
      -N * bulkChart N y₀ v^2 / 2 := by
    field_simp
  rw [hc,hx, inv_div, div_pow]
  push_cast
  have hS : sN N ≠ 0 := (Real.sqrt_pos.2 (by positivity : 0 < 2*N)).ne'
  rw [inv_pow]
  field_simp [hS, (Real.sqrt_pos.2 hN).ne', (Real.sqrt_pos.2 (wallNorm_pos N hN k)).ne']
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (N : ℂ)^k * (N : ℂ)⁻¹^k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hNc, one_pow]
  linear_combination ((Polynomial.eval (sN N * bulkChart N y₀ v) (herm k) : ℝ) : ℂ) * hz

#print axioms bulkPhysicalBasis_ae
#print axioms bulkPhysicalValue_normalization

end GinibreWall
