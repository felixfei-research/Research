import EHZContactGaugeRigidity
import EHZPositiveSymplecticSquareRoot

/-!
Literal normalized convex-body conclusion of the EHZ nonsmooth rigidity
direction, starting at the unit self-polar and unit contact-plane
conclusions of the planar geometry. Neither those conclusions nor the
capacity identities leading to them are assumed to be library theorems.
-/

noncomputable section
open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace EHZQuarterTurn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance restrictedRealBodyHilbert : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- With the actual normalized geometric inputs, the literal gauge-unit
body is a linear symplectic image of the Euclidean unit ball. -/
theorem normalized_body_symplectic_ellipsoid_of_selfPolar_contactPlanes
    [FiniteDimensional ℝ E] (g : E → ℝ) (hCont : Continuous g)
    (hNonneg : ∀ v, 0 ≤ g v) (hDef : ∀ v, g v = 0 → v = 0)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v)
    (hSubadd : ∀ u v, g (u + v) ≤ g u + g v)
    (hPolar : SymplecticUnitPolar g mintyComplexStructure)
    (hPlane : UnitContactPlaneWitness g mintyComplexStructure) :
    ∃ U : E ≃ₗ[ℝ] E,
      (∀ x y, ⟪mintyComplexStructure (U x), U y⟫_ℝ = ⟪mintyComplexStructure x, y⟫_ℝ) ∧
      {x : E | g x ≤ 1} = U '' Metric.closedBall (0 : E) 1 := by
  obtain ⟨S, hGauge, hPos, hSym, hSymp⟩ :=
    quadratic_symplectic_gauge_of_selfPolar_contactPlanes g hCont hNonneg hDef hHom hSubadd
      hPolar hPlane
  exact symplectic_unit_ball_image_of_quadratic_gauge g S mintyComplexStructure
    hNonneg hGauge hSym hPos hSymp

end EHZQuarterTurn

#print axioms EHZQuarterTurn.normalized_body_symplectic_ellipsoid_of_selfPolar_contactPlanes
