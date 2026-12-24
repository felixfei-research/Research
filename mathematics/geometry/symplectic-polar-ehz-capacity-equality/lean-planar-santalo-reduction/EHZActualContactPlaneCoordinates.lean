import EHZActualConvexBodyLagrangianReductionIdentities
import EHZActualPlanarSaturationEllipse

noncomputable section
open Set
open LinearMap (BilinForm)
namespace EHZQuarterTurn

section ActualSymplecticPlane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def contactPlaneMap (x y : E) : RealPlane →ₗ[ℝ] E :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y

def contactPlaneCoords (B : BilinForm ℝ E) (x y : E) : E →ₗ[ℝ] RealPlane :=
  (-B y).prod (B x)

abbrev contactPlane (x y : E) : Submodule ℝ E := LinearMap.range (contactPlaneMap x y)

theorem contactPlaneMap_apply (x y : E) (p : RealPlane) :
    contactPlaneMap x y p = p.1 • x + p.2 • y := rfl

theorem contactPlaneCoords_apply (B : BilinForm ℝ E) (x y z : E) :
    contactPlaneCoords B x y z = (-B y z, B x z) := rfl

theorem contactPlane_pairing (B : BilinForm ℝ E) (hAlt : B.IsAlt)
    (x y : E) (hxy : B x y=1) (p q : RealPlane) :
    B (contactPlaneMap x y p) (contactPlaneMap x y q) = planeCross p q := by
  have hyx : B y x = -1 := (hAlt.neg_eq x y).symm.trans (by rw [hxy])
  simp only [contactPlaneMap_apply,LinearMap.BilinForm.add_left,LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,hAlt.self_eq_zero,hxy,hyx,planeCross]
  ring

theorem contactPlaneCoords_map (B : BilinForm ℝ E) (hAlt : B.IsAlt)
    (x y : E) (hxy : B x y=1) (p : RealPlane) :
    contactPlaneCoords B x y (contactPlaneMap x y p)=p := by
  have hyx : B y x = -1 := (hAlt.neg_eq x y).symm.trans (by rw [hxy])
  rw [contactPlaneCoords_apply,contactPlaneMap_apply]
  apply Prod.ext <;> simp only [Prod.fst,Prod.snd,LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_right,hAlt.self_eq_zero,hxy,hyx] <;> ring

theorem contactPlaneCoords_vanish_orthogonal (B : BilinForm ℝ E)
    (x y : E) (z : E) (hz : z∈B.orthogonal (contactPlane x y)) :
    contactPlaneCoords B x y z=0 := by
  have hxmem : x ∈ contactPlane x y := ⟨(1,0),by simp [contactPlaneMap_apply]⟩
  have hymem : y ∈ contactPlane x y := ⟨(0,1),by simp [contactPlaneMap_apply]⟩
  rw [contactPlaneCoords_apply,hz x hxmem,hz y hymem,neg_zero]
  rfl

theorem contactPlane_decomposition_orthogonal (B : BilinForm ℝ E) (hAlt : B.IsAlt)
    (x y : E) (hxy : B x y=1) (z : E) :
    z-contactPlaneMap x y (contactPlaneCoords B x y z) ∈ B.orthogonal (contactPlane x y) := by
  intro w hw
  obtain ⟨p,rfl⟩ := hw
  change B (contactPlaneMap x y p) (z-contactPlaneMap x y (contactPlaneCoords B x y z))=0
  rw [LinearMap.BilinForm.sub_right,contactPlane_pairing B hAlt x y hxy,contactPlaneCoords_apply,planeCross,
    contactPlaneMap_apply,LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_left]
  ring

theorem contactPlane_complement_nondegenerate (B : BilinForm ℝ E)
    (hAlt : B.IsAlt) (hB : B.Nondegenerate) (x y : E) (hxy : B x y=1) :
    (B.restrict (B.orthogonal (contactPlane x y))).Nondegenerate := by
  intro v hv
  apply Subtype.ext
  apply hB (v:E)
  intro z
  let p := contactPlaneCoords B x y z
  let u : B.orthogonal (contactPlane x y) :=
    ⟨z-contactPlaneMap x y p,contactPlane_decomposition_orthogonal B hAlt x y hxy z⟩
  have hU : B (v:E) (u:E)=0 := hv u
  have hW : B (contactPlaneMap x y p) (v:E)=0 := v.property _ ⟨p,rfl⟩
  have hW' : B (v:E) (contactPlaneMap x y p)=0 := by rw [← hAlt.neg_eq,hW,neg_zero]
  have he : z = contactPlaneMap x y p+(u:E) := by change z=_; dsimp [u]; abel
  rw [he,LinearMap.BilinForm.add_right,hW',hU,add_zero]

def actualContactPlaneReducedBody (B : BilinForm ℝ E) (x y : E)
    (V : Submodule ℝ (B.orthogonal (contactPlane x y))) (X : Set E) : Set RealPlane :=
  {p | ∃ v : V, contactPlaneMap x y p + (((v : B.orthogonal (contactPlane x y)) : E)) ∈ X}

theorem actualContactPlaneReducedBody_eq_projected (B : BilinForm ℝ E) (hAlt : B.IsAlt)
    (x y : E) (hxy : B x y=1)
    (V : Submodule ℝ (B.orthogonal (contactPlane x y))) (X : Set E) :
    actualContactPlaneReducedBody B x y V X =
      contactPlaneCoords B x y '' (X ∩ ↑((contactPlane x y) ⊔
        V.map (B.orthogonal (contactPlane x y)).subtype)) := by
  let F := B.orthogonal (contactPlane x y)
  ext p
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨contactPlaneMap x y p+((v:F):E),⟨hv,?_⟩,?_⟩
    · apply Submodule.mem_sup.mpr
      exact ⟨contactPlaneMap x y p,⟨p,rfl⟩,((v:F):E),⟨(v:F),v.property,rfl⟩,rfl⟩
    · rw [map_add,contactPlaneCoords_map B hAlt x y hxy,
        contactPlaneCoords_vanish_orthogonal B x y _ (v:F).property,add_zero]
  · rintro ⟨z,⟨hz,hzS⟩,rfl⟩
    obtain ⟨w,hw,a,ha,hwa⟩ := Submodule.mem_sup.mp hzS
    obtain ⟨p,rfl⟩ := hw
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp ha
    subst z
    change contactPlaneCoords B x y (contactPlaneMap x y p+(v:E)) ∈ _
    rw [map_add,contactPlaneCoords_map B hAlt x y hxy,
      contactPlaneCoords_vanish_orthogonal B x y (v:E) v.property,add_zero]
    exact ⟨⟨v,hv⟩,hz⟩

theorem actualContactPlaneReducedBody_data (B : BilinForm ℝ E) (hAlt : B.IsAlt)
    (x y : E) (hxy : B x y=1)
    (V : Submodule ℝ (B.orthogonal (contactPlane x y))) (X : Set E)
    (hX : IsCompact X) (hConv : Convex ℝ X)
    (hSym : ∀ z∈X,-z∈X) (h0 : 0∈interior X) :
    IsCompact (actualContactPlaneReducedBody B x y V X) ∧
      Convex ℝ (actualContactPlaneReducedBody B x y V X) ∧
      (∀ p∈actualContactPlaneReducedBody B x y V X,-p∈actualContactPlaneReducedBody B x y V X) ∧
      (0:RealPlane)∈interior (actualContactPlaneReducedBody B x y V X) := by
  let W := contactPlane x y
  let F := B.orthogonal W
  let P := W ⊔ V.map F.subtype
  have hEq := actualContactPlaneReducedBody_eq_projected B hAlt x y hxy V X
  have hPC : IsClosed (P : Set E) := P.closed_of_finiteDimensional
  refine ⟨?_,?_,?_,?_⟩
  · rw [hEq]
    exact (hX.inter_right hPC).image (contactPlaneCoords B x y).continuous_of_finiteDimensional
  · rw [hEq]
    exact (hConv.inter P.convex).linear_image (contactPlaneCoords B x y)
  · rintro p ⟨v,hv⟩
    refine ⟨-v,?_⟩
    change contactPlaneMap x y (-p) + -((v:F):E) ∈ X
    rw [map_neg,← neg_add]
    exact hSym _ hv
  · let U : Set RealPlane := contactPlaneMap x y ⁻¹' interior X
    have hU : IsOpen U := isOpen_interior.preimage (contactPlaneMap x y).continuous_of_finiteDimensional
    have h0U : (0:RealPlane)∈U := by change contactPlaneMap x y 0 ∈ interior X; rw [map_zero]; exact h0
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (hU.mem_nhds h0U)
    intro p hp
    refine ⟨0,?_⟩
    change contactPlaneMap x y p+0 ∈ X
    rw [add_zero]
    exact interior_subset hp

end ActualSymplecticPlane
end EHZQuarterTurn

#print axioms EHZQuarterTurn.contactPlane_pairing
#print axioms EHZQuarterTurn.contactPlane_complement_nondegenerate
#print axioms EHZQuarterTurn.actualContactPlaneReducedBody_data
