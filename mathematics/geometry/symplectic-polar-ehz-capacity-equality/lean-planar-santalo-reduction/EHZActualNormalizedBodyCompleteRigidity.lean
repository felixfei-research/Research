import EHZActualNormalizedReductionConsequences
import EHZNormalizedBodySymplecticEllipsoid

noncomputable section
open Set
open scoped InnerProductSpace RealInnerProductSpace
namespace EHZQuarterTurn
section ActualNormalizedRigidity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance restrictedRealBodyHilbertForReduction : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- The original alternating symplectic form ω(x,y)=⟪Jx,y⟫ on the actual
real restriction of the complex Hilbert space. -/
def actualHilbertSymplecticForm : LinearMap.BilinForm ℝ E where
  toFun x := (innerSL ℝ (mintyComplexStructure x)).toLinearMap
  map_add' x y := by
    ext z
    change ⟪mintyComplexStructure (x+y),z⟫_ℝ = ⟪mintyComplexStructure x,z⟫_ℝ+⟪mintyComplexStructure y,z⟫_ℝ
    rw [map_add,inner_add_left]
  map_smul' r x := by
    ext z
    change ⟪mintyComplexStructure (r • x),z⟫_ℝ = r*⟪mintyComplexStructure x,z⟫_ℝ
    rw [map_smul,real_inner_smul_left]

theorem actualHilbertSymplecticForm_apply (x y : E) :
    actualHilbertSymplecticForm x y=⟪mintyComplexStructure x,y⟫_ℝ := rfl

private theorem actualHilbertJ_sq (x : E) : mintyComplexStructure (mintyComplexStructure x)=-x := by
  change Complex.I • (Complex.I • x)=-x
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

private theorem actualHilbertJ_skew (x y : E) :
    ⟪mintyComplexStructure x,y⟫_ℝ = -⟪x,mintyComplexStructure y⟫_ℝ := by
  change (⟪Complex.I • x,y⟫_ℂ).re= -(⟪x,Complex.I • y⟫_ℂ).re
  have hL : ⟪Complex.I • x,y⟫_ℂ=star Complex.I*⟪x,y⟫_ℂ := by
    simpa only [starRingEnd_apply] using (inner_smul_left (𝕜 := ℂ) x y Complex.I)
  have hR : ⟪x,Complex.I • y⟫_ℂ=Complex.I*⟪x,y⟫_ℂ := inner_smul_right (𝕜 := ℂ) x y Complex.I
  have hI : star Complex.I= -Complex.I := by simpa only [Complex.star_def] using Complex.conj_I
  rw [hL,hR,hI,neg_mul,Complex.neg_re]

theorem actualHilbertSymplecticForm_alternating :
    (actualHilbertSymplecticForm : LinearMap.BilinForm ℝ E).IsAlt := by
  intro x
  change ⟪mintyComplexStructure x,x⟫_ℝ=0
  have h := actualHilbertJ_skew x x
  have hc : ⟪x,mintyComplexStructure x⟫_ℝ = ⟪mintyComplexStructure x,x⟫_ℝ := real_inner_comm _ _
  linarith only [h,hc]

theorem actualHilbertSymplecticForm_nondegenerate :
    (actualHilbertSymplecticForm : LinearMap.BilinForm ℝ E).Nondegenerate := by
  intro x hx
  have h : ⟪mintyComplexStructure x,mintyComplexStructure x⟫_ℝ=0 := hx _
  have hJ : mintyComplexStructure x=0 := real_inner_self_nonpos.mp h.le
  have he := actualHilbertJ_sq x
  rw [hJ,map_zero] at he
  exact neg_eq_zero.mp he.symm

/-- Normalized geometric rigidity for the actual ambient origin-symmetric
convex body, now starting only from the exact area inequalities for its
genuine Lagrangian reductions rather than assuming self-polarity or the
contact planes. The physical EHZ capacity-to-area/monotonicity interface
remains an external cited theorem; the complete normalized rigidity
deduction from these inequalities is checked in Lean. -/
theorem actualNormalizedBody_symplectic_ellipsoid_from_reduction_area_lower_bounds
    [FiniteDimensional ℝ E] (K : ConvexBody E)
    (h0 : (0:E)∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E))
    (hAreas : ActualNormalizedReductionAreaLowerBounds actualHilbertSymplecticForm (K:Set E)) :
    ∃ U : E ≃ₗ[ℝ] E,
      (∀ x y, ⟪mintyComplexStructure (U x),U y⟫_ℝ=⟪mintyComplexStructure x,y⟫_ℝ) ∧
      (K:Set E)=U '' Metric.closedBall (0:E) 1 := by
  let B : LinearMap.BilinForm ℝ E := actualHilbertSymplecticForm
  obtain ⟨hBody,hContact⟩ := actualNormalizedConvexBody_self_polar_and_contact_plane B
    actualHilbertSymplecticForm_alternating actualHilbertSymplecticForm_nondegenerate K h0 hSym hAreas
  obtain ⟨hCont,hNN,hDef,hHom,hSub,hUnit⟩ := actualConvexBody_minkowskiGauge_and_unit_set K h0 hSym
  let g := gauge (K:Set E)
  have hMem (w : E) : g w≤1 ↔ w∈(K:Set E) := by
    change w∈{x | gauge (K:Set E) x≤1} ↔ w∈(K:Set E)
    rw [hUnit]
  have hPolar : SymplecticUnitPolar g mintyComplexStructure := by
    intro w
    simp only [hMem]
    change w∈(K:Set E) ↔ w∈gaugeSymplecticPolar B (K:Set E)
    exact Iff.of_eq (congrArg (fun s : Set E => w∈s) hBody)
  have hPlane : UnitContactPlaneWitness g mintyComplexStructure := by
    intro x y hx hy hxy a b
    have hG := hContact x y ((hMem x).mp hx.le) ((hMem y).mp hy.le) hxy a b
    change g (a • x+b • y)=Real.sqrt (a^2+b^2) at hG
    rw [hG,Real.sq_sqrt (by positivity)]
  obtain ⟨U,hU,hImage⟩ := normalized_body_symplectic_ellipsoid_of_selfPolar_contactPlanes g
    hCont hNN hDef hHom hSub hPolar hPlane
  exact ⟨U,hU,hUnit.symm.trans hImage⟩

end ActualNormalizedRigidity
end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualHilbertSymplecticForm_alternating
#print axioms EHZQuarterTurn.actualHilbertSymplecticForm_nondegenerate
#print axioms EHZQuarterTurn.actualNormalizedBody_symplectic_ellipsoid_from_reduction_area_lower_bounds
