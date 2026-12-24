import EHZActualCapacityEqualityClassification

noncomputable section
open Set MeasureTheory
open scoped Pointwise InnerProductSpace RealInnerProductSpace
namespace EHZQuarterTurn
section FullManuscript
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
local instance restrictedRealBodyHilbertForManuscript : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- Even the previously known Berezovik--Karasev bound follows here from
the actual reduction monotonicity, dimension-two recognition, and the
proved literal planar Santaló inequality, rather than an assumed bound.
Nontrivial E matches the paper's n≥1. -/
theorem actualEHZ_capacity_product_bound_from_cited_interfaces
    [Nontrivial E] (c : Set E → ℝ) (c₂ : Set RealPlane → ℝ) (facts : ActualEHZCitedFacts c c₂)
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E)) :
    c (K:Set E)*c (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E))≤Real.pi^2 := by
  let B : LinearMap.BilinForm ℝ E := actualHilbertSymplecticForm
  have hB : B.Nondegenerate := actualHilbertSymplecticForm_nondegenerate
  have hAlt : B.IsAlt := actualHilbertSymplecticForm_alternating
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  have hEx : ∃ y : E,B x y≠0 := by
    by_contra! hn
    exact hx (hB x hn)
  obtain ⟨z,hz⟩ := hEx
  let y := (B x z)⁻¹ • z
  have hxy : B x y=1 := by
    change B x ((B x z)⁻¹ • z)=1
    rw [LinearMap.BilinForm.smul_right,inv_mul_cancel₀ hz]
  let W := contactPlane x y
  let F := B.orthogonal W
  let e := actualContactPlaneEquiv B hAlt x y hxy
  have hF := contactPlane_complement_nondegenerate B hAlt hB x y hxy
  obtain ⟨_,hGreat⟩ := (actualConvexBody_lagrangian_reduction_polarity_and_reconstruction
    K h0 hSym B hAlt hB W hF).2 (e (0,0))
  obtain ⟨V,hV,_⟩ := hGreat.1
  let D := actualContactPlaneReducedBody B x y V (K:Set E)
  have hD := actualContactPlaneReducedBody_data B hAlt x y hxy V (K:Set E) K.isCompact K.convex hSym h0
  obtain ⟨hA,hAp⟩ := actualCapacity_both_reduction_lower_bounds c c₂ facts K h0 hSym x y hxy V hV
  change c (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E))≤
    (volume:Measure RealPlane).real (actualContactPlaneReducedBody B x y V (gaugeSymplecticPolar B (K:Set E))) at hAp
  rw [actualContactPlaneReducedBody_polar_commutes B hAlt hB x y hxy K h0 hSym V hV,
    planar_symplectic_polar_area_eq_euclidean_polar_area] at hAp
  have hc := facts.positive _ (actualCenteredSymmetricBody_convexBody K h0 hSym)
  have hcp := facts.positive _ (show ActualCenteredSymmetricBody
    (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E)) from actualHilbertPolarBody_data K h0 hSym)
  exact (mul_le_mul hA hAp hcp.le (hc.le.trans hA)).trans
    (ordinary_planar_santalo_actual_nonsmooth D hD.1 hD.2.1 hD.2.2.1 hD.2.2.2).1

/-- Pure set-level self-polarity for an alternating form implies central
symmetry, with the original one-sided polar convention. -/
theorem actualSelfPolar_implies_centered_symmetry
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hAlt : B.IsAlt) (X : Set V)
    (hP : X=gaugeSymplecticPolar B X) : ∀ x∈X,-x∈X := by
  intro x hx
  have hxP : x∈gaugeSymplecticPolar B X := hP ▸ hx
  rw [hP]
  intro y hy
  have hyP : y∈gaugeSymplecticPolar B X := hP ▸ hy
  have he := hyP x hx
  change B y (-x)≤1
  rw [LinearMap.BilinForm.neg_right,hAlt.neg_eq]
  exact he

/-- The paper's consequence does not need to assume symmetry separately
on the self-polar side. -/
theorem actualEHZ_self_polar_maximizer_full_consequence
    (c : Set E → ℝ) (c₂ : Set RealPlane → ℝ) (facts : ActualEHZCitedFacts c c₂)
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) :
    ((K:Set E)=gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E) ∧ c (K:Set E)=Real.pi) ↔
      ∃ U : E ≃ₗ[ℝ] E,
        (∀ x y, ⟪mintyComplexStructure (U x),U y⟫_ℝ=⟪mintyComplexStructure x,y⟫_ℝ) ∧
        (K:Set E)=U '' Metric.closedBall (0:E) 1 := by
  constructor
  · intro h
    have hSym := actualSelfPolar_implies_centered_symmetry actualHilbertSymplecticForm
      actualHilbertSymplecticForm_alternating (K:Set E) h.1
    exact (actualEHZ_self_polar_capacity_pi_classification c c₂ facts K h0 hSym).mp h
  · rintro ⟨U,hU,hImage⟩
    rw [hImage]
    constructor
    · rw [actualPolar_symplectic_image _ _ U hU,actualHilbertUnitBall_self_polar]
    · exact (facts.symplecticInvariant _ actualCenteredSymmetricBody_unitBall U hU).trans facts.normalizedUnitBall

/-- Literal complete main manuscript theorem for the original EHZ
capacity-product equality argument, stated relative to precisely the
external cited capacity properties in ActualEHZCitedFacts. No conditional
regularity, contact-plane, polar, area or analytic rigidity inputs beyond
those stated capacity facts. The actual EHZ capacity construction and
proof of the cited capacity theory are not part of this formalization. -/
theorem actualEHZ_capacity_product_main_manuscript
    [Nontrivial E] (c : Set E → ℝ) (c₂ : Set RealPlane → ℝ) (facts : ActualEHZCitedFacts c c₂)
    (K : ConvexBody E) (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E)) :
    c (K:Set E)*c (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E))≤Real.pi^2 ∧
    (c (K:Set E)*c (gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E))=Real.pi^2 ↔
      ∃ r : ℝ, 0<r ∧ ∃ U : E ≃ₗ[ℝ] E,
        (∀ x y, ⟪mintyComplexStructure (U x),U y⟫_ℝ=⟪mintyComplexStructure x,y⟫_ℝ) ∧
        (K:Set E)=r • (U '' Metric.closedBall (0:E) 1)) ∧
    (((K:Set E)=gaugeSymplecticPolar actualHilbertSymplecticForm (K:Set E) ∧ c (K:Set E)=Real.pi) ↔
      ∃ U : E ≃ₗ[ℝ] E,
        (∀ x y, ⟪mintyComplexStructure (U x),U y⟫_ℝ=⟪mintyComplexStructure x,y⟫_ℝ) ∧
        (K:Set E)=U '' Metric.closedBall (0:E) 1) :=
  ⟨actualEHZ_capacity_product_bound_from_cited_interfaces c c₂ facts K h0 hSym,
    actualEHZ_capacity_product_equality_classification c c₂ facts K h0 hSym,
    actualEHZ_self_polar_maximizer_full_consequence c c₂ facts K h0⟩

end FullManuscript
end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualEHZ_capacity_product_bound_from_cited_interfaces
#print axioms EHZQuarterTurn.actualSelfPolar_implies_centered_symmetry
#print axioms EHZQuarterTurn.actualEHZ_self_polar_maximizer_full_consequence
#print axioms EHZQuarterTurn.actualEHZ_capacity_product_main_manuscript
