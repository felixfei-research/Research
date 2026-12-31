import SemidiskRotatedTangentSource
import SteklovActualDiameterReflection
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

def PhysicalDiameterChart.mirror {Ω:Set Point} (P:PhysicalDiameterChart Ω):PhysicalDiameterChart Ω where
  body:=P.body.actualMirroredBody
  D:=P.D
  positive:=P.positive
  A:=actualDiameterMirror.symm.trans P.A
  b:=P.b
  F:=P.F.trans actualDiameterMirror.toHomeomorph
  inverseAffine:=by
    intro z
    change P.F.symm (actualDiameterMirror.symm z)=_
    rw [P.inverseAffine]
    rfl
  mappedInterior:=by
    rw [P.mappedInterior]
    have H:interior P.body.actualMirroredBody.carrier=actualDiameterMirror '' interior P.body.carrier:=
      (actualDiameterMirror.toHomeomorph.image_interior _).symm
    rw [H,image_image]
    congr 1
    funext z
    simp [Homeomorph.trans_apply,Function.comp_apply]
  mappedClosure:=by
    rw [P.mappedClosure]
    change _= (P.F.trans actualDiameterMirror.toHomeomorph).symm '' (actualDiameterMirror '' P.body.carrier)
    rw [image_image]
    congr 1
    funext z
    simp [Homeomorph.trans_apply,Function.comp_apply]

def roofEpsilon (k:ℕ):ℝ:=1/(k+3:ℝ)

theorem roofEpsilon_pos (k:ℕ):0<roofEpsilon k:=by unfold roofEpsilon;positivity

theorem roofTrim_cover (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):
    ∃ k:ℕ,t∈roofTrim (roofEpsilon k) := by
  let d:=min t (1-t)
  have hd:0<d:=lt_min ht.1 (sub_pos.mpr ht.2)
  obtain ⟨k,hk⟩:=exists_nat_gt (1/d)
  have he:roofEpsilon k<d:=by
    unfold roofEpsilon
    apply (div_lt_iff₀ (by positivity : 0<(k:ℝ)+3)).2
    have H:1<d*(k:ℝ):=by
      have H:= (div_lt_iff₀ hd).mp hk
      linarith only [H]
    nlinarith
  exact ⟨k,⟨he.le.trans (min_le_left _ _),by linarith [he.le.trans (min_le_right t (1-t))]⟩⟩

theorem actualRoof_cover_except_ends {Ω:Set Point} (P:PhysicalDiameterChart Ω) :
    physicalCoord ⁻¹' frontier Ω ⊆
      ({P.F.symm (planeCart 0 0),P.F.symm (planeCart 1 0)}:Set Plane) ∪
      (⋃ k:ℕ,actualRoofCurve P (roofEpsilon k) '' roofTrim (roofEpsilon k)) ∪
      (⋃ k:ℕ,actualRoofCurve P.mirror (roofEpsilon k) '' roofTrim (roofEpsilon k)) := by
  rw [physicalChart_frontier P,P.body.actual_frontier_eq_two_full_graphs,image_union]
  rintro z (⟨q,⟨t,ht,rfl⟩,rfl⟩|⟨q,⟨t,ht,rfl⟩,rfl⟩)
  · by_cases hEnd:t=0∨t=1
    · left;left
      have H:=P.body.section_ends_zero hEnd (P.body.roof_mem ht)
      change P.F.symm (planeCart t (P.body.roof t)) ∈ _
      rw [H]
      rcases hEnd with rfl|rfl <;> simp
    · left;right
      obtain ⟨k,hk⟩:=roofTrim_cover t ⟨lt_of_le_of_ne ht.1 (by exact ((Ne.symm (not_or.mp hEnd).1))),lt_of_le_of_ne ht.2 (not_or.mp hEnd).2⟩
      exact mem_iUnion.mpr ⟨k,⟨t,hk,roofCurve_apply P hk⟩⟩
  · by_cases hEnd:t=0∨t=1
    · left;left
      have H:=P.body.section_ends_zero hEnd (P.body.floor_mem ht)
      change P.F.symm (planeCart t (P.body.floor t)) ∈ _
      rw [H]
      rcases hEnd with rfl|rfl <;> simp
    · right
      obtain ⟨k,hk⟩:=roofTrim_cover t ⟨lt_of_le_of_ne ht.1 (by exact ((Ne.symm (not_or.mp hEnd).1))),lt_of_le_of_ne ht.2 (not_or.mp hEnd).2⟩
      refine mem_iUnion.mpr ⟨k,⟨t,hk,?_⟩⟩
      rw [roofCurve_apply P.mirror hk]
      change P.F.symm (actualDiameterMirror.symm (planeCart t (P.body.actualMirroredBody.roof t)))=
        P.F.symm (planeCart t (P.body.floor t))
      rw [P.body.actual_mirrored_roof_eq ht]
      congr 1
      apply actualDiameterMirror.injective
      rw [LinearIsometryEquiv.apply_symm_apply,actualDiameterMirror_apply_planeCart]

#print axioms roofTrim_cover
#print axioms actualRoof_cover_except_ends
end SemidiskPhysical
