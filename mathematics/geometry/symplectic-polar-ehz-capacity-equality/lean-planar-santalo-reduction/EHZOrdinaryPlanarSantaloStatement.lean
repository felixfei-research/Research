import EHZNormalizedPlanarEllipsePolar
import EHZPlanarSymplecticPolarEuclideanArea

open Set MeasureTheory

namespace EHZQuarterTurn

/-- Ordinary centered planar Blaschke--Santalo, stated using dot-product
polarity and product Lebesgue measure; the equality class is the centered
positive quadratic ellipses. This shared declaration is a theorem statement only. -/
def EHZOrdinaryPlanarSantalo : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → Convex ℝ K → (∀ p ∈ K, -p ∈ K) →
    (0 : ℝ × ℝ) ∈ interior K →
    let A := (volume : Measure (ℝ × ℝ)).real K *
      (volume : Measure (ℝ × ℝ)).real (planarCoordinateEuclideanPolar K)
    A ≤ Real.pi ^ 2 ∧
      (A = Real.pi ^ 2 → ∃ a b c : ℝ, 0 < a ∧ 0 < a * c - b ^ 2 ∧
        K = {p | normalizedEllipseQ a b c p.1 p.2 ≤ 1})

end EHZQuarterTurn
