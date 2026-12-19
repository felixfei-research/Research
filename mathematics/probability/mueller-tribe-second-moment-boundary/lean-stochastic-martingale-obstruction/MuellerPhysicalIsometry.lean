import MuellerPhysicalCoordinates
import Mathlib.Analysis.InnerProductSpace.ProdL2
open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal Topology InnerProductSpace
namespace MuellerMartingale
noncomputable section
open MuellerPair

theorem laplacian_comp_isometry {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (e : E ≃ₗᵢ[ℝ] G) (f : G → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    laplacian (f ∘ e) x = laplacian f (e x) := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map e)]
  change (∑ i, iteratedFDeriv ℝ 2 (f ∘ e.toContinuousLinearEquiv.toContinuousLinearMap) x ![b i,b i]) = _
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by norm_num)]
  simp only [OrthonormalBasis.map_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j <;> rfl

def relativeLp {d : ℕ} (z : WithLp 2 (Euc d × Euc d)) : WithLp 2 (Euc d × Euc d) :=
  WithLp.toLp 2 (relativePair (WithLp.ofLp z))

theorem relativeLp_involution (d : ℕ) : Function.Involutive (relativeLp (d:=d)) := by
  intro z
  simp only [relativeLp, WithLp.ofLp_toLp]
  rw [relativePair_involution d (WithLp.ofLp z),WithLp.toLp_ofLp]

theorem relativeLp_norm_sq {d : ℕ} (z : WithLp 2 (Euc d × Euc d)) :
    ‖relativeLp z‖^2 = ‖z‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(Real.sqrt 2)⁻¹ • (z.ofLp.1+z.ofLp.2)‖^2 +
    ‖(Real.sqrt 2)⁻¹ • (z.ofLp.1-z.ofLp.2)‖^2 = ‖z.ofLp.1‖^2+‖z.ofLp.2‖^2
  simp only [norm_smul, Real.norm_of_nonneg
    (inv_nonneg.2 (Real.sqrt_nonneg _)),mul_pow]
  rw [← mul_add]
  have hPar := parallelogram_law_with_norm ℝ z.ofLp.1 z.ofLp.2
  simp only [← pow_two] at hPar
  rw [hPar]
  have h : (Real.sqrt 2)⁻¹ ^ 2 = (1/2:ℝ) := by
    rw [inv_pow,Real.sq_sqrt (by norm_num)]; norm_num
  rw [h]
  ring

def relativeLpIsometry (d : ℕ) :
    WithLp 2 (Euc d × Euc d) ≃ₗᵢ[ℝ] WithLp 2 (Euc d × Euc d) where
  toFun := relativeLp
  invFun := relativeLp
  left_inv := relativeLp_involution d
  right_inv := relativeLp_involution d
  map_add' x y := by
    apply (WithLp.ofLp_injective 2)
    apply Prod.ext
    · change (Real.sqrt 2)⁻¹ • ((x.ofLp.1+y.ofLp.1)+(x.ofLp.2+y.ofLp.2)) =
         (Real.sqrt 2)⁻¹ • (x.ofLp.1+x.ofLp.2)+(Real.sqrt 2)⁻¹ • (y.ofLp.1+y.ofLp.2)
      module
    · change (Real.sqrt 2)⁻¹ • ((x.ofLp.1+y.ofLp.1)-(x.ofLp.2+y.ofLp.2)) =
         (Real.sqrt 2)⁻¹ • (x.ofLp.1-x.ofLp.2)+(Real.sqrt 2)⁻¹ • (y.ofLp.1-y.ofLp.2)
      module
  map_smul' c x := by
    apply (WithLp.ofLp_injective 2)
    apply Prod.ext
    · change (Real.sqrt 2)⁻¹ • (c • x.ofLp.1+c • x.ofLp.2) =
         c • ((Real.sqrt 2)⁻¹ • (x.ofLp.1+x.ofLp.2))
      module
    · change (Real.sqrt 2)⁻¹ • (c • x.ofLp.1-c • x.ofLp.2) =
         c • ((Real.sqrt 2)⁻¹ • (x.ofLp.1-x.ofLp.2))
      module
  norm_map' x :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (relativeLp_norm_sq x)

def splitPairIsometry (d : ℕ) : PairE (d:=d) ≃ₗᵢ[ℝ] WithLp 2 (Euc d × Euc d) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d+d)).symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ℝ))

theorem splitPairIsometry_readout {d : ℕ} (x : PairE (d:=d)) :
    (splitPairIsometry d x).ofLp = pairCoordinate d x := by
  apply Prod.ext
  · ext i
    change x (finSumFinEquiv (Sum.inl i)) = x (finSumFinEquiv (Sum.inl i))
    rfl
  · ext i
    change x (finSumFinEquiv (Sum.inr i)) = x (finSumFinEquiv (Sum.inr i))
    rfl

def physicalPairIsometry (d : ℕ) : WithLp 2 (Euc d × Euc d) ≃ₗᵢ[ℝ] PairE (d:=d) :=
  (relativeLpIsometry d).trans (splitPairIsometry d).symm

theorem physicalPairIsometry_readout {d : ℕ} (z : WithLp 2 (Euc d × Euc d)) :
    physicalPairIsometry d z = physicalToNormal d z.ofLp := by
  apply (pairCoordinate d).injective
  rw [normalized_pair_coordinates, ← splitPairIsometry_readout]
  change (splitPairIsometry d ((splitPairIsometry d).symm (relativeLp z))).ofLp = _
  rw [(splitPairIsometry d).apply_symm_apply]
  rfl

theorem actual_pair_laplacian_normalized {d : ℕ} (f : PairE (d:=d) → ℝ) (hf : ContDiff ℝ 2 f)
    (z : WithLp 2 (Euc d × Euc d)) :
    laplacian (fun w : WithLp 2 (Euc d × Euc d) => f (physicalToNormal d w.ofLp)) z =
    laplacian f (physicalToNormal d z.ofLp) := by
  simp_rw [← physicalPairIsometry_readout]
  exact laplacian_comp_isometry (physicalPairIsometry d) f hf z

#print axioms actual_pair_laplacian_normalized
#print axioms relativeLpIsometry
#print axioms laplacian_comp_isometry
#print axioms relativeLp_norm_sq
end
end MuellerMartingale
