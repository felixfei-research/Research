import EHZActualContactPlaneCoordinates

noncomputable section
open Set MeasureTheory
open LinearMap (BilinForm)
open scoped Pointwise
namespace EHZQuarterTurn

section GaugeTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def actualContactPlaneEquiv (B : BilinForm ℝ E) (hAlt : B.IsAlt)
    (x y : E) (hxy : B x y=1) : RealPlane ≃ₗ[ℝ] contactPlane x y :=
  LinearEquiv.ofInjective (contactPlaneMap x y) (by
    intro p q hp
    have hh := congrArg (contactPlaneCoords B x y) hp
    simpa only [contactPlaneCoords_map B hAlt x y hxy] using hh)

theorem actualContactPlaneEquiv_coe (B : BilinForm ℝ E) (hAlt : B.IsAlt)
    (x y : E) (hxy : B x y=1) (p : RealPlane) :
    ((actualContactPlaneEquiv B hAlt x y hxy p : contactPlane x y):E)=contactPlaneMap x y p := rfl

theorem actualContactPlaneReducedBody_polar_commutes (B : BilinForm ℝ E)
    (hAlt : B.IsAlt) (hB : B.Nondegenerate) (x y : E) (hxy : B x y=1)
    (K : ConvexBody E) (h0 : 0∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E))
    (V : Submodule ℝ (B.orthogonal (contactPlane x y)))
    (hV : V=(B.restrict (B.orthogonal (contactPlane x y))).orthogonal V) :
    actualContactPlaneReducedBody B x y V (gaugeSymplecticPolar B (K:Set E)) =
      planarCoordinateSymplecticPolar (actualContactPlaneReducedBody B x y V (K:Set E)) := by
  let e := actualContactPlaneEquiv B hAlt x y hxy
  let W := contactPlane x y
  have hF := contactPlane_complement_nondegenerate B hAlt hB x y hxy
  have hRed := (actualConvexBody_lagrangian_reduction_polarity_and_reconstruction K h0 hSym B hAlt hB W hF).1 V hV
  have hmem (p : RealPlane) (X : Set E) :
      p∈actualContactPlaneReducedBody B x y V X ↔ e p∈lagrangianReducedBody W V X := Iff.rfl
  ext p
  rw [hmem,hRed]
  change (∀ w∈lagrangianReducedBody W V (K:Set E), B (w:E) (e p:E)≤1) ↔
     ∀ q∈actualContactPlaneReducedBody B x y V (K:Set E),planeCross q p≤1
  constructor
  · intro h q hq
    have hh := h (e q) ((hmem q (K:Set E)).mp hq)
    change B (contactPlaneMap x y q) (contactPlaneMap x y p) ≤1 at hh
    simpa only [contactPlane_pairing B hAlt x y hxy] using hh
  · intro h w hw
    obtain ⟨q,rfl⟩ := e.surjective w
    change B (contactPlaneMap x y q) (contactPlaneMap x y p)≤1
    rw [contactPlane_pairing B hAlt x y hxy]
    exact h q ((hmem q (K:Set E)).mpr hw)

theorem actualContactPlaneReducedBody_gauge (B : BilinForm ℝ E) (hAlt : B.IsAlt)
    (x y : E) (hxy : B x y=1)
    (V : Submodule ℝ (B.orthogonal (contactPlane x y))) (X : Set E) (p : RealPlane) :
    gauge (lagrangianReducedBody (contactPlane x y) V X) (actualContactPlaneEquiv B hAlt x y hxy p) =
      gauge (actualContactPlaneReducedBody B x y V X) p := by
  let e := actualContactPlaneEquiv B hAlt x y hxy
  let W := contactPlane x y
  let A := lagrangianReducedBody W V X
  let D := actualContactPlaneReducedBody B x y V X
  change gauge A (e p) = gauge D p
  unfold gauge
  congr 1
  ext r
  change (0<r ∧ e p ∈ r • A) ↔ (0<r ∧ p∈r • D)
  by_cases hr : 0<r
  · simp only [hr,true_and]
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne',mem_smul_set_iff_inv_smul_mem₀ hr.ne',← LinearEquiv.map_smul]
    rfl
  · simp [hr]

theorem actualPlaneUnitDisk_gauge (p : RealPlane) :
    gauge actualPlaneUnitDisk p=Real.sqrt (p.1^2+p.2^2) := by
  let a := Real.sqrt (p.1^2+p.2^2)
  have ha : 0≤a := Real.sqrt_nonneg _
  have ha2 : a^2=p.1^2+p.2^2 := Real.sq_sqrt (by positivity)
  have hTest (r : ℝ) (hr : 0<r) :
      p∈r • actualPlaneUnitDisk ↔ a≤r := by
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    change (r⁻¹*p.1)^2+(r⁻¹*p.2)^2≤1 ↔ a≤r
    have he : (r⁻¹*p.1)^2+(r⁻¹*p.2)^2 = (p.1^2+p.2^2)/r^2 := by field_simp <;> ring
    rw [he,div_le_iff₀ (sq_pos_of_pos hr),one_mul,← ha2]
    constructor <;> intro h <;> nlinarith [sq_nonneg (r-a)]
  let S : Set ℝ := {r | 0<r ∧ a≤r}
  have hSet : {r : ℝ | 0<r ∧ p∈r • actualPlaneUnitDisk}=S := by
    ext r
    change (0<r ∧ p∈r • actualPlaneUnitDisk) ↔ (0<r∧a≤r)
    constructor
    · rintro ⟨hr,h⟩; exact ⟨hr,(hTest r hr).mp h⟩
    · rintro ⟨hr,h⟩; exact ⟨hr,(hTest r hr).mpr h⟩
  change sInf {r : ℝ | 0<r ∧ p∈r • actualPlaneUnitDisk}=a
  rw [hSet]
  have hB : BddBelow S := ⟨a,fun r hr => hr.2⟩
  have hNE : S.Nonempty := ⟨a+1,by exact ⟨by positivity,by linarith⟩⟩
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact csInf_le hB (show a+ε∈S from ⟨add_pos_of_nonneg_of_pos ha hε,le_add_of_nonneg_right hε.le⟩)
  · exact le_csInf hNE (fun r hr => hr.2)

/-- The genuine original ambient contact-plane conclusion (3.1), without
assuming a planar-coordinate identification, an ellipse gauge, an attained
fiber infimum, or separately supplied reconstruction. The remaining
capacity input is precisely the two real-area inequalities for all the
literal reductions, which the manuscript obtains from capacity monotonicity
and planar capacity=area. -/
theorem actualConvexBody_contact_plane_from_area_lower_bounds
    (B : BilinForm ℝ E) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (K : ConvexBody E) (h0 : 0∈interior (K:Set E)) (hSym : ∀ z∈(K:Set E),-z∈(K:Set E))
    (x y : E) (hxy : B x y=1) (hx : x∈(K:Set E)) (hy : y∈(K:Set E))
    (hAreas : ∀ V : Submodule ℝ (B.orthogonal (contactPlane x y)),
      V=(B.restrict (B.orthogonal (contactPlane x y))).orthogonal V →
      Real.pi≤(volume:Measure RealPlane).real (actualContactPlaneReducedBody B x y V (K:Set E)) ∧
      Real.pi≤(volume:Measure RealPlane).real (actualContactPlaneReducedBody B x y V
        (gaugeSymplecticPolar B (K:Set E)))) :
    ∀ a b : ℝ, gauge (K:Set E) (a • x+b • y) = Real.sqrt (a^2+b^2) := by
  let W := contactPlane x y
  let F := B.orthogonal W
  let e := actualContactPlaneEquiv B hAlt x y hxy
  have hF := contactPlane_complement_nondegenerate B hAlt hB x y hxy
  have hDisc (V : Submodule ℝ F) (hV : V=(B.restrict F).orthogonal V) :
      actualContactPlaneReducedBody B x y V (K:Set E) = actualPlaneUnitDisk := by
    let D := actualContactPlaneReducedBody B x y V (K:Set E)
    have hData := actualContactPlaneReducedBody_data B hAlt x y hxy V (K:Set E)
      K.isCompact K.convex hSym h0
    obtain ⟨hA,hAω⟩ := hAreas V hV
    rw [actualContactPlaneReducedBody_polar_commutes B hAlt hB x y hxy K h0 hSym V hV] at hAω
    obtain ⟨⟨a,b,c,ha,hdet,hQ⟩,_⟩ :=
      actualPlanarSaturation_is_normalized_ellipse D hData.1 hData.2.1 hData.2.2.1 hData.2.2.2 hA hAω
    have hxD : (1,0)∈D := by
      refine ⟨0,?_⟩
      change contactPlaneMap x y (1,0)+0∈(K:Set E)
      simpa [contactPlaneMap_apply] using hx
    have hyD : (0,1)∈D := by
      refine ⟨0,?_⟩
      change contactPlaneMap x y (0,1)+0∈(K:Set E)
      simpa [contactPlaneMap_apply] using hy
    rw [hQ] at hxD hyD
    change normalizedEllipseQ a b c 1 0≤1 at hxD
    change normalizedEllipseQ a b c 0 1≤1 at hyD
    have hc : 0<c := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hn,sq_nonneg b]
    obtain ⟨rfl,rfl,rfl⟩ := normalized_contact_ellipse_identity a b c ha hc hdet hxD hyD
    change D=actualPlaneUnitDisk
    rw [hQ]
    ext p
    change normalizedEllipseQ 1 0 1 p.1 p.2≤1 ↔ p.1^2+p.2^2≤1
    simp [normalizedEllipseQ]
  intro a b
  let p : RealPlane := (a,b)
  let w : W := e p
  have hRec := (actualConvexBody_lagrangian_reduction_polarity_and_reconstruction K h0 hSym B hAlt hB W hF).2 w
  obtain ⟨_,hGreat⟩ := hRec
  obtain ⟨V,hV,hEq⟩ := hGreat.1
  change gauge (K:Set E) (contactPlaneMap x y p)=gauge (lagrangianReducedBody W V (K:Set E)) (e p) at hEq
  rw [actualContactPlaneReducedBody_gauge B hAlt x y hxy V (K:Set E) p,hDisc V hV,actualPlaneUnitDisk_gauge] at hEq
  exact hEq

end GaugeTransport
end EHZQuarterTurn

#print axioms EHZQuarterTurn.actualContactPlaneReducedBody_polar_commutes
#print axioms EHZQuarterTurn.actualContactPlaneReducedBody_gauge
#print axioms EHZQuarterTurn.actualPlaneUnitDisk_gauge
#print axioms EHZQuarterTurn.actualConvexBody_contact_plane_from_area_lower_bounds
