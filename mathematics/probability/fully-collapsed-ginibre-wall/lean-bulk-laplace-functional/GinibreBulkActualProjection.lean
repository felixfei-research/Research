import GinibreBulkPhysicalColumnGram
import GinibreBulkDyson

open MeasureTheory Matrix Finset
open scoped Matrix ComplexConjugate
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

def bulkPhysicalK (n : ℕ) (y₀ a : ℝ) (x y : ℝ × ℝ) : ℂ :=
  bulkKernelFinite n y₀ a x.1 x.2 y.1 y.2

theorem bulk_actual_kernel_projection (n : ℕ) (y₀ a : ℝ) :
    Integrable (fun t => bulkPhysicalK n y₀ a t t) bulkHalfPlane ∧
      (∫ t, bulkPhysicalK n y₀ a t t ∂bulkHalfPlane) = (n+1:ℕ) ∧
      (∀ x y, Integrable (fun t => bulkPhysicalK n y₀ a x t * bulkPhysicalK n y₀ a t y) bulkHalfPlane) ∧
      (∀ x y, (∫ t, bulkPhysicalK n y₀ a x t * bulkPhysicalK n y₀ a t y ∂bulkHalfPlane) =
        bulkPhysicalK n y₀ a x y) := by
  let W := wallGramExp (n+1) (bulkN n) a
  let F := fun (t : ℝ × ℝ) (i : Fin (n+1)) => bulkOfficialPhi n y₀ a t.1 t.2 i
  let H := fun (t : ℝ × ℝ) (i : Fin (n+1)) => star (F t i)
  let d := fun y => W⁻¹ *ᵥ H y
  let c := fun x => F x ᵥ* W⁻¹
  let K := bulkPhysicalK n y₀ a
  have hu : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp (bulkOfficialMatrix_isUnit n y₀ a)
  have hpair (i j) : Integrable (fun t => H t i * F t j) bulkHalfPlane :=
    bulkOfficialPhi_pair_integrable n y₀ a i j
  have hgram (i j) : (∫ t,H t i * F t j ∂bulkHalfPlane) = W i j :=
    bulk_actual_physical_columns_gram n y₀ a i j
  have h1 (x y) : K x y = ∑ i, F x i * d y i := bulk_actual_official_kernel _ _ _ _ _ _ _
  have h2 (x y) : K x y = ∑ j, c x j * H y j := by
    rw [h1]
    unfold d c
    simp only [Matrix.mulVec,Matrix.vecMul,dotProduct, Finset.mul_sum,Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have h3 (x) : K x x = ∑ i,∑ j, (W⁻¹ i j)*(H x j*F x i) := by
    rw [h1]
    unfold d
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h4 : ∀ y j, Integrable (fun t => H t j*K t y) bulkHalfPlane := by
    intro y j
    simp_rw [h1,Finset.mul_sum,← mul_assoc]
    exact integrable_finset_sum _ (fun _ _ => (hpair _ _).mul_const _)
  have h5 (y j) : (∫ t,H t j*K t y ∂bulkHalfPlane) = H y j := by
    simp_rw [h1,Finset.mul_sum,← mul_assoc]
    rw [integral_finset_sum _ (fun _ _ => (hpair _ _).mul_const _)]
    simp_rw [integral_mul_const,hgram]
    change (W *ᵥ (W⁻¹ *ᵥ H y)) j = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
  refine ⟨?_,?_,?_,?_⟩
  · change Integrable (fun t => K t t) bulkHalfPlane
    simp_rw [h3]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hpair j i).const_mul _))
  · change (∫ t,K t t ∂bulkHalfPlane) = _
    simp_rw [h3]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hpair j i).const_mul _))]
    simp_rw [integral_finset_sum _ (fun j _ => (hpair j _).const_mul _),integral_const_mul,hgram]
    change (∑ i, (W⁻¹*W) i i) = _
    rw [Matrix.nonsing_inv_mul _ hu]
    simp
  · intro x y
    change Integrable (fun t => K x t * K t y) bulkHalfPlane
    simp_rw [h2 x,Finset.sum_mul,mul_assoc]
    exact integrable_finset_sum _ (fun j _ => (h4 y j).const_mul _)
  · intro x y
    change (∫ t,K x t * K t y ∂bulkHalfPlane) = K x y
    simp_rw [h2 x,Finset.sum_mul,mul_assoc]
    rw [integral_finset_sum _ (fun j _ => (h4 y j).const_mul _)]
    simp_rw [integral_const_mul,h5]

theorem bulk_actual_correlation_contraction (n k : ℕ) (y₀ a : ℝ) (x : Fin k → ℝ × ℝ) :
    (∫ t, bulkCorrDet (bulkPhysicalK n y₀ a) (k+1) (bulkCons t x) ∂bulkHalfPlane) =
      (((n+1:ℕ):ℂ)-k)*bulkCorrDet (bulkPhysicalK n y₀ a) k x := by
  obtain ⟨hi,ht,hp,hproj⟩ := bulk_actual_kernel_projection n y₀ a
  exact bulkDyson_integral_contraction _ _ _ hi ht hp hproj k x

#print axioms bulk_actual_correlation_contraction
end
end GinibreWall
