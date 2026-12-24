import EHZActualPlanarPolarAreaFromAngularSupport
import EHZOrdinaryPlanarSantaloStatement

noncomputable section
open Set MeasureTheory

namespace EHZQuarterTurn

/-- Literal nonsmooth primal support-area formula. The derivative is the
actual a.e. derivative of the support, and the area is the actual product
Lebesgue measure. This is a single geometric input, not planar Santaló. -/
def PrimalPlanarAngularAreaFormula : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → Convex ℝ K → (∀ p ∈ K, -p ∈ K) →
    (0 : ℝ × ℝ) ∈ interior K →
    (volume : Measure (ℝ × ℝ)).real K =
      ∫ t in (0 : ℝ)..Real.pi,
        actualPlanarAngularSupport K t ^ 2 - deriv (actualPlanarAngularSupport K) t ^ 2

/-- The exact ordinary theorem consumed by the genuine Lagrangian reduction
bridge. Only the literal primal area formula and one scalar sharp
antiperiodic inequality remain explicit; polar area, actual nonsmooth
support regularity, phase integration, and the actual set-equality ellipse
extraction are derived in this source chain. -/
theorem ordinary_planar_santalo_from_primal_area_and_scalar_wirtinger
    (hArea : PrimalPlanarAngularAreaFormula)
    (hScalar : SharpScalarAntiperiodicWirtinger) :
    EHZOrdinaryPlanarSantalo := by
  intro K hKC hKV hKS hK0
  let h := actualPlanarAngularSupport K
  obtain ⟨L, m, M, hm, hlow, hupp, hLip, hPer, hdm, hdb, hdae⟩ :=
    actual_planar_support_nonsmooth_data K hKC hKS hK0
  obtain ⟨hbound, hclassification⟩ := planar_santalo_antiperiodic_phase hScalar h (deriv h)
    L m M L hm L.coe_nonneg hlow hupp hLip hPer hdm hdb hdae
  have hA : (volume : Measure (ℝ × ℝ)).real K =
      ∫ t in (0 : ℝ)..Real.pi, h t ^ 2 - deriv h t ^ 2 :=
    hArea K hKC hKV hKS hK0
  have hP : (volume : Measure (ℝ × ℝ)).real (planarCoordinateEuclideanPolar K) =
      ∫ t in (0 : ℝ)..Real.pi, 1 / h t ^ 2 :=
    actual_planar_euclidean_polar_area_eq_angular_integral K hKC hKS hK0
  change (volume : Measure (ℝ × ℝ)).real K *
      (volume : Measure (ℝ × ℝ)).real (planarCoordinateEuclideanPolar K) ≤ Real.pi ^ 2 ∧ _
  rw [hA, hP]
  refine ⟨hbound, fun he => ?_⟩
  obtain ⟨a, b, c, d, hh⟩ := hclassification he
  apply actual_planar_support_first_harmonics_is_positive_quadratic_ellipse K hKC hKV
    ⟨0, interior_subset hK0⟩ (fun t => hm.trans_le (hlow t)) a b c d
  exact hh

#print axioms ordinary_planar_santalo_from_primal_area_and_scalar_wirtinger

end EHZQuarterTurn
