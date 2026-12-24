import EHZActualHilbertPolarBody

noncomputable section
open Set MeasureTheory
open scoped Pointwise InnerProductSpace RealInnerProductSpace
namespace EHZQuarterTurn

/-- Precisely the geometric domain used by the cited capacity results. -/
def ActualCenteredSymmetricBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) : Prop :=
  IsCompact X ∧ Convex ℝ X ∧ (∀ z∈X,-z∈X) ∧ 0∈interior X

section CitedCapacityInterface
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
local instance restrictedRealBodyHilbertForFullCapacity : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- The exact external cited capacity facts used in the manuscript. The
functions c and c₂ are capacity interfaces on actual literal bodies;
this is not a Lean definition of Ekeland--Hofer--Zehnder capacity.
Invariance, degree-two homogeneity, normalized unit ball, positivity,
planar capacity=area and nondecrease under symmetric linear reductions
are explicit. The remaining entire rigidity argument is a theorem below. -/
structure ActualEHZCitedFacts (c : Set E → ℝ) (c₂ : Set RealPlane → ℝ) : Prop where
  positive : ∀ X, ActualCenteredSymmetricBody X → 0<c X
  homogeneous : ∀ X, ActualCenteredSymmetricBody X → ∀ r : ℝ, 0<r → c (r • X)=r^2*c X
  symplecticInvariant : ∀ X, ActualCenteredSymmetricBody X →
    ∀ U : E ≃ₗ[ℝ] E,
    (∀ x y, actualHilbertSymplecticForm (U x) (U y)=actualHilbertSymplecticForm x y) →
      c (U '' X)=c X
  normalizedUnitBall : c (Metric.closedBall (0:E) 1)=Real.pi
  planarRecognition : ∀ Y : Set RealPlane, ActualCenteredSymmetricBody Y →
    c₂ Y=(volume:Measure RealPlane).real Y
  symmetricReductionNondecrease : ∀ X, ActualCenteredSymmetricBody X →
    ∀ x y : E, actualHilbertSymplecticForm x y=1 →
      ∀ V : Submodule ℝ (actualHilbertSymplecticForm.orthogonal (contactPlane x y)),
        V=(actualHilbertSymplecticForm.restrict
          (actualHilbertSymplecticForm.orthogonal (contactPlane x y))).orthogonal V →
        c X≤c₂ (actualContactPlaneReducedBody actualHilbertSymplecticForm x y V X)

theorem actualCenteredSymmetricBody_convexBody (K : ConvexBody E)
    (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E)) :
    ActualCenteredSymmetricBody (K:Set E) :=
  ⟨K.isCompact,K.convex,hSym,h0⟩

theorem actualCenteredSymmetricBody_positive_dilation (X : Set E) (hX : ActualCenteredSymmetricBody X)
    (r : ℝ) (hr : 0<r) : ActualCenteredSymmetricBody (r • X) := by
  refine ⟨hX.1.smul _,hX.2.1.smul _,?_,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    rw [← smul_neg]
    exact ⟨-x,hX.2.2.1 x hx,rfl⟩
  · rw [interior_smul₀ hr.ne']
    exact ⟨0,hX.2.2.2,smul_zero _⟩

theorem actualCenteredSymmetricBody_linear_image (X : Set E) (hX : ActualCenteredSymmetricBody X)
    (U : E ≃ₗ[ℝ] E) : ActualCenteredSymmetricBody (U '' X) := by
  refine ⟨hX.1.image U.toContinuousLinearEquiv.continuous,hX.2.1.linear_image U.toLinearMap,?_,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨-x,hX.2.2.1 x hx,U.map_neg x⟩
  · have he := U.toContinuousLinearEquiv.toHomeomorph.image_interior X
    change U '' interior X=interior (U '' X) at he
    rw [← he]
    exact ⟨0,hX.2.2.2,U.map_zero⟩

theorem actualCenteredSymmetricBody_unitBall : ActualCenteredSymmetricBody (Metric.closedBall (0:E) 1) := by
  refine ⟨isCompact_closedBall _ _,convex_closedBall _ _,?_,?_⟩
  · intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz ⊢
    rwa [norm_neg]
  · apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) Metric.ball_subset_closedBall

/-- Apply exactly the cited symmetric reduction monotonicity and actual
2D recognition to both K and its actual compact convex polar. -/
theorem actualCapacity_both_reduction_lower_bounds
    (c : Set E → ℝ) (c₂ : Set RealPlane → ℝ) (facts : ActualEHZCitedFacts c c₂)
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E))
    (x y : E) (hxy : actualHilbertSymplecticForm x y=1)
    (V : Submodule ℝ (actualHilbertSymplecticForm.orthogonal (contactPlane x y)))
    (hV : V=(actualHilbertSymplecticForm.restrict
      (actualHilbertSymplecticForm.orthogonal (contactPlane x y))).orthogonal V) :
    c (K:Set E) ≤ (volume:Measure RealPlane).real
      (actualContactPlaneReducedBody actualHilbertSymplecticForm x y V (K:Set E)) ∧
    c (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E)) ≤
      (volume:Measure RealPlane).real
      (actualContactPlaneReducedBody actualHilbertSymplecticForm x y V
        (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E))) := by
  let P := gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E)
  let KP := actualHilbertPolarConvexBody K h0 hSym
  have hK := actualCenteredSymmetricBody_convexBody K h0 hSym
  have hP : ActualCenteredSymmetricBody P := actualHilbertPolarBody_data K h0 hSym
  have hData1 : ActualCenteredSymmetricBody (actualContactPlaneReducedBody actualHilbertSymplecticForm x y V (K:Set E)) :=
    actualContactPlaneReducedBody_data _ actualHilbertSymplecticForm_alternating x y hxy V _ hK.1 hK.2.1 hK.2.2.1 hK.2.2.2
  have hData2 : ActualCenteredSymmetricBody (actualContactPlaneReducedBody actualHilbertSymplecticForm x y V P) :=
    actualContactPlaneReducedBody_data _ actualHilbertSymplecticForm_alternating x y hxy V _ hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  have hA := facts.symmetricReductionNondecrease (K:Set E) hK x y hxy V hV
  have hAp := facts.symmetricReductionNondecrease P hP x y hxy V hV
  rw [facts.planarRecognition _ hData1] at hA
  rw [facts.planarRecognition _ hData2] at hAp
  exact ⟨hA,hAp⟩

/-- All literal reduced areas of a body of two normalized capacities pi
are at least pi. This uses exactly the prior cited capacity interface. -/
theorem actualCapacity_normalized_reduction_area_lower_bounds
    (c : Set E → ℝ) (c₂ : Set RealPlane → ℝ) (facts : ActualEHZCitedFacts c c₂)
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E))
    (hc : c (K:Set E)=Real.pi)
    (hcp : c (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E))=Real.pi) :
    ActualNormalizedReductionAreaLowerBounds actualHilbertSymplecticForm (K:Set E) := by
  intro x y hxy V hV
  have h := actualCapacity_both_reduction_lower_bounds c c₂ facts K h0 hSym x y hxy V hV
  rwa [hc,hcp] at h

/-- The converse capacity product for a genuine positive dilate of a
linear symplectic image of the unit ball, without assuming polarity
covariance, which was proved in the preceding source. -/
theorem actualCapacity_product_of_symplectic_ball_dilation
    (c : Set E → ℝ) (c₂ : Set RealPlane → ℝ) (facts : ActualEHZCitedFacts c c₂)
    (r : ℝ) (hr : 0<r) (U : E ≃ₗ[ℝ] E)
    (hU : ∀ x y, actualHilbertSymplecticForm (U x) (U y)=actualHilbertSymplecticForm x y) :
    c (r • (U '' Metric.closedBall (0:E) 1)) *
      c (gaugeSymplecticPolar actualHilbertSymplecticForm (r • (U '' Metric.closedBall (0:E) 1))) =
      Real.pi^2 := by
  let D := U '' Metric.closedBall (0:E) 1
  have hD : ActualCenteredSymmetricBody D := actualCenteredSymmetricBody_linear_image _
    actualCenteredSymmetricBody_unitBall U
  have hCD : c D=Real.pi := (facts.symplecticInvariant _ actualCenteredSymmetricBody_unitBall U hU).trans facts.normalizedUnitBall
  have hPD : gaugeSymplecticPolar actualHilbertSymplecticForm D=D := by
    change gaugeSymplecticPolar actualHilbertSymplecticForm (U '' Metric.closedBall (0:E) 1)=D
    rw [actualPolar_symplectic_image _ _ U hU,actualHilbertUnitBall_self_polar]
  change c (r • D)*c (gaugeSymplecticPolar actualHilbertSymplecticForm (r • D))=Real.pi^2
  rw [actualPolar_positive_dilation _ _ r hr,hPD,facts.homogeneous D hD r hr,
    facts.homogeneous D hD r⁻¹ (inv_pos.mpr hr),hCD]
  field_simp [hr.ne']

/-- Complete unnormalized equality classification of the actual convex
body, relative solely to the explicitly listed standard/cited capacity
facts. The original EHZ capacity function is not constructed here. -/
theorem actualEHZ_capacity_product_equality_classification
    (c : Set E → ℝ) (c₂ : Set RealPlane → ℝ) (facts : ActualEHZCitedFacts c c₂)
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E)) :
    c (K:Set E)*c (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E))=Real.pi^2 ↔
      ∃ r : ℝ, 0<r ∧ ∃ U : E ≃ₗ[ℝ] E,
        (∀ x y, ⟪mintyComplexStructure (U x),U y⟫_ℝ=⟪mintyComplexStructure x,y⟫_ℝ) ∧
        (K:Set E)=r • (U '' Metric.closedBall (0:E) 1) := by
  let X := (K:Set E)
  let P := gaugeSymplecticPolar actualHilbertSymplecticForm X
  have hX := actualCenteredSymmetricBody_convexBody K h0 hSym
  have hP : ActualCenteredSymmetricBody P := actualHilbertPolarBody_data K h0 hSym
  constructor
  · intro hprod
    let r := Real.sqrt (Real.pi/c X)
    obtain ⟨hr,hcr,hcpr⟩ := actual_capacity_normalizing_radius (c X) (c P)
      (facts.positive X hX) (facts.positive P hP) hprod
    let L : ConvexBody E := r • K
    have hL : (L:Set E)=r • X := rfl
    have hLd : ActualCenteredSymmetricBody (L:Set E) := actualCenteredSymmetricBody_positive_dilation X hX r hr
    have hc : c (L:Set E)=Real.pi := by
      rw [hL,facts.homogeneous X hX r hr]
      exact hcr
    have hcp : c (gaugeSymplecticPolar actualHilbertSymplecticForm (L:Set E))=Real.pi := by
      rw [hL,actualPolar_positive_dilation _ _ r hr]
      change c (r⁻¹ • P)=Real.pi
      rw [facts.homogeneous P hP _ (inv_pos.mpr hr)]
      change (r⁻¹)^2*c P=Real.pi
      have he : (r⁻¹)^2*c P=c P/r^2 := by ring
      rw [he]
      exact hcpr
    have hAreas := actualCapacity_normalized_reduction_area_lower_bounds c c₂ facts L hLd.2.2.2 hLd.2.2.1 hc hcp
    obtain ⟨U,hU,hImage⟩ := actualNormalizedBody_symplectic_ellipsoid_from_reduction_area_lower_bounds
      L hLd.2.2.2 hLd.2.2.1 hAreas
    refine ⟨r⁻¹,inv_pos.mpr hr,U,hU,?_⟩
    change X=r⁻¹ • (U '' Metric.closedBall (0:E) 1)
    rw [← hImage,hL,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  · rintro ⟨r,hr,U,hU,hEq⟩
    rw [hEq]
    exact actualCapacity_product_of_symplectic_ball_dilation c c₂ facts r hr U hU

/-- Actual symmetric self-polar capacity-pi maximizers are exactly
linear symplectic unit balls (the original concluding assertion). -/
theorem actualEHZ_self_polar_capacity_pi_classification
    (c : Set E → ℝ) (c₂ : Set RealPlane → ℝ) (facts : ActualEHZCitedFacts c c₂)
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E)) :
    ((K:Set E)=gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E) ∧ c (K:Set E)=Real.pi) ↔
      ∃ U : E ≃ₗ[ℝ] E,
        (∀ x y, ⟪mintyComplexStructure (U x),U y⟫_ℝ=⟪mintyComplexStructure x,y⟫_ℝ) ∧
        (K:Set E)=U '' Metric.closedBall (0:E) 1 := by
  constructor
  · rintro ⟨hP,hc⟩
    have hcp : c (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E))=Real.pi := by rw [← hP,hc]
    have hA := actualCapacity_normalized_reduction_area_lower_bounds c c₂ facts K h0 hSym hc hcp
    exact actualNormalizedBody_symplectic_ellipsoid_from_reduction_area_lower_bounds K h0 hSym hA
  · rintro ⟨U,hU,hImage⟩
    rw [hImage]
    constructor
    · rw [actualPolar_symplectic_image _ _ U hU,actualHilbertUnitBall_self_polar]
    · exact (facts.symplecticInvariant _ actualCenteredSymmetricBody_unitBall U hU).trans facts.normalizedUnitBall

end CitedCapacityInterface
end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualCapacity_both_reduction_lower_bounds
#print axioms EHZQuarterTurn.actualCapacity_normalized_reduction_area_lower_bounds
#print axioms EHZQuarterTurn.actualCapacity_product_of_symplectic_ball_dilation
#print axioms EHZQuarterTurn.actualEHZ_capacity_product_equality_classification
#print axioms EHZQuarterTurn.actualEHZ_self_polar_capacity_pi_classification
