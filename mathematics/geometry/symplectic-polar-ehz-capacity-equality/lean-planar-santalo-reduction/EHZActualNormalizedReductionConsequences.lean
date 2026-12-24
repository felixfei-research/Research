import EHZActualContactPlaneSaturation

noncomputable section
open Set MeasureTheory
open LinearMap (BilinForm)
namespace EHZQuarterTurn
section GlobalReduction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The only geometric input not identified here with EHZ capacities:
both actual reduced bodies have symplectic area at least pi in every
symplectic plane. The coordinates are fixed by each pair with pairing 1. -/
def ActualNormalizedReductionAreaLowerBounds (B : BilinForm ℝ E) (X : Set E) : Prop :=
  ∀ x y : E, B x y=1 →
    ∀ V : Submodule ℝ (B.orthogonal (contactPlane x y)),
      V=(B.restrict (B.orthogonal (contactPlane x y))).orthogonal V →
      Real.pi≤(volume:Measure RealPlane).real (actualContactPlaneReducedBody B x y V X) ∧
      Real.pi≤(volume:Measure RealPlane).real (actualContactPlaneReducedBody B x y V (gaugeSymplecticPolar B X))

/-- The actual equality of every reduced body with its polar, with all
coordinate and compact convex body hypotheses supplied by prior proofs. -/
theorem actualReducedBody_self_polar_from_all_area_lower_bounds
    (B : BilinForm ℝ E) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (K : ConvexBody E) (h0 : 0∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E))
    (hAreas : ActualNormalizedReductionAreaLowerBounds B (K:Set E))
    (x y : E) (hxy : B x y=1)
    (V : Submodule ℝ (B.orthogonal (contactPlane x y)))
    (hV : V=(B.restrict (B.orthogonal (contactPlane x y))).orthogonal V) :
    actualContactPlaneReducedBody B x y V (K:Set E) =
      planarCoordinateSymplecticPolar (actualContactPlaneReducedBody B x y V (K:Set E)) := by
  let D := actualContactPlaneReducedBody B x y V (K:Set E)
  obtain ⟨hK,hCV,hS,hI⟩ := actualContactPlaneReducedBody_data B hAlt x y hxy V (K:Set E)
    K.isCompact K.convex hSym h0
  obtain ⟨hA,hAp⟩ := hAreas x y hxy V hV
  rw [actualContactPlaneReducedBody_polar_commutes B hAlt hB x y hxy K h0 hSym V hV] at hAp
  exact (actualPlanarSaturation_is_normalized_ellipse D hK hCV hS hI hA hAp).2

/-- Section 3's global self-polarity of the actual ambient body. The proof
avoids assuming reconstruction for the polar or imposing any artificial
closedness condition: one inclusion uses pairwise polar inequalities
in the actual reduced bodies, and the reverse uses the attained gauge
reconstruction of the original compact convex body. -/
theorem actualConvexBody_self_polar_from_all_reduction_areas
    (B : BilinForm ℝ E) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (K : ConvexBody E) (h0 : 0∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E))
    (hAreas : ActualNormalizedReductionAreaLowerBounds B (K:Set E)) :
    (K:Set E)=gaugeSymplecticPolar B (K:Set E) := by
  ext z
  constructor
  · intro hz x hx
    by_contra! hh
    let q := B x z
    let y := q⁻¹ • z
    have hq : 0<q := zero_lt_one.trans hh
    have hxy : B x y=1 := by
      change B x (q⁻¹ • z)=1
      rw [LinearMap.BilinForm.smul_right]
      change q⁻¹*q=1
      exact inv_mul_cancel₀ hq.ne'
    let W := contactPlane x y
    let e := actualContactPlaneEquiv B hAlt x y hxy
    have hF := contactPlane_complement_nondegenerate B hAlt hB x y hxy
    obtain ⟨_,hGreat⟩ := (actualConvexBody_lagrangian_reduction_polarity_and_reconstruction
      K h0 hSym B hAlt hB W hF).2 (e (1,0))
    obtain ⟨V,hV,_⟩ := hGreat.1
    let D := actualContactPlaneReducedBody B x y V (K:Set E)
    have hD := actualReducedBody_self_polar_from_all_area_lower_bounds B hAlt hB K h0 hSym hAreas
      x y hxy V hV
    have h1 : (1,0)∈D := by
      refine ⟨0,?_⟩
      change contactPlaneMap x y (1,0)+0∈(K:Set E)
      simpa [contactPlaneMap_apply] using hx
    have h2 : (0,q)∈D := by
      refine ⟨0,?_⟩
      change contactPlaneMap x y (0,q)+0∈(K:Set E)
      rw [contactPlaneMap_apply,add_zero]
      change (0:ℝ) • x+q • (q⁻¹ • z) ∈(K:Set E)
      rw [zero_smul,zero_add,smul_inv_smul₀ hq.ne']
      exact hz
    have hPol : (0,q)∈planarCoordinateSymplecticPolar D := hD ▸ h2
    have hPair := hPol (1,0) h1
    change (1:ℝ)*q-0*0≤1 at hPair
    have hqle : q≤1 := by simpa using hPair
    exact (not_le_of_gt hh) hqle
  · intro hz
    by_cases hZ : z=0
    · rw [hZ]; exact interior_subset h0
    have hEx : ∃ w : E, B w z≠0 := by
      by_contra! h
      have hz0 := hB.flip z h
      exact hZ hz0
    obtain ⟨w,hw⟩ := hEx
    let x := (B w z)⁻¹ • w
    have hxz : B x z=1 := by
      change B ((B w z)⁻¹ • w) z=1
      rw [LinearMap.BilinForm.smul_left,inv_mul_cancel₀ hw]
    let W := contactPlane x z
    let e := actualContactPlaneEquiv B hAlt x z hxz
    have hF := contactPlane_complement_nondegenerate B hAlt hB x z hxz
    obtain ⟨_,hGreat⟩ := (actualConvexBody_lagrangian_reduction_polarity_and_reconstruction
      K h0 hSym B hAlt hB W hF).2 (e (0,1))
    obtain ⟨V,hV,hEq⟩ := hGreat.1
    let D := actualContactPlaneReducedBody B x z V (K:Set E)
    have hD := actualReducedBody_self_polar_from_all_area_lower_bounds B hAlt hB K h0 hSym hAreas
      x z hxz V hV
    have hzRed : (0,1)∈actualContactPlaneReducedBody B x z V (gaugeSymplecticPolar B (K:Set E)) := by
      refine ⟨0,?_⟩
      change contactPlaneMap x z (0,1)+0∈gaugeSymplecticPolar B (K:Set E)
      simpa [contactPlaneMap_apply] using hz
    rw [actualContactPlaneReducedBody_polar_commutes B hAlt hB x z hxz K h0 hSym V hV,← hD] at hzRed
    change gauge (K:Set E) (contactPlaneMap x z (0,1)) =
      gauge (lagrangianReducedBody W V (K:Set E)) (e (0,1)) at hEq
    rw [actualContactPlaneReducedBody_gauge B hAlt x z hxz V (K:Set E) (0,1)] at hEq
    have hg : gauge (K:Set E) z≤1 := by
      have hh := gauge_le_one_of_mem hzRed
      rw [← hEq] at hh
      simpa [contactPlaneMap_apply] using hh
    obtain ⟨_,_,_,_,_,hUnit⟩ := actualConvexBody_minkowskiGauge_and_unit_set K h0 hSym
    rw [← hUnit]
    exact hg

/-- The actual ambient normalized consequences of Section 3 as one statement.
Every actual two-dimensional capacity interface has been exposed solely
as a real-area lower bound, and the remaining geometric deductions are formal. -/
theorem actualNormalizedConvexBody_self_polar_and_contact_plane
    (B : BilinForm ℝ E) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (K : ConvexBody E) (h0 : 0∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E))
    (hAreas : ActualNormalizedReductionAreaLowerBounds B (K:Set E)) :
    (K:Set E)=gaugeSymplecticPolar B (K:Set E) ∧
      ∀ x y : E, x∈(K:Set E) → y∈(K:Set E) → B x y=1 →
        ∀ a b : ℝ, gauge (K:Set E) (a • x+b • y)=Real.sqrt (a^2+b^2) := by
  refine ⟨actualConvexBody_self_polar_from_all_reduction_areas B hAlt hB K h0 hSym hAreas,?_⟩
  intro x y hx hy hxy
  exact actualConvexBody_contact_plane_from_area_lower_bounds B hAlt hB K h0 hSym x y hxy hx hy
    (hAreas x y hxy)

end GlobalReduction
end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualReducedBody_self_polar_from_all_area_lower_bounds
#print axioms EHZQuarterTurn.actualConvexBody_self_polar_from_all_reduction_areas
#print axioms EHZQuarterTurn.actualNormalizedConvexBody_self_polar_and_contact_plane
