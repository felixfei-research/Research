import ASEPActualFiniteOrbitBallSupport
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def anchorOrbitShifts (B:Finset Site) (a:Site):Finset (Fin 2→ℤ):=
  B.image (fun z=>jointIndex (a.1-z.1) (a.2-z.2))

theorem anchorOrbitShifts_mem {n:ℕ} (A:JointDegreeRep n) (a:Site) (p:Fin 2→ℤ)
    (hp:a∈jointPhysicalShift A p):p∈anchorOrbitShifts A.val.val.val a:=by
  unfold jointPhysicalShift verticalShiftCloud horizontalShiftCloud at hp
  obtain ⟨x,hx,he⟩:=Finset.mem_map.mp hp
  obtain ⟨z,hz,he'⟩:=Finset.mem_map.mp hx
  refine Finset.mem_image.mpr ⟨z,hz,?_⟩
  have he1:z.1+p 0=a.1:=by
    change verticalShiftSite (p 1) x=a at he
    change horizontalShiftSite (p 0) z=x at he'
    rw [←he'] at he
    exact congrArg Prod.fst he
  have he2:z.2+p 1=a.2:=by
    change verticalShiftSite (p 1) x=a at he
    change horizontalShiftSite (p 0) z=x at he'
    rw [←he'] at he
    exact congrArg Prod.snd he
  funext i
  fin_cases i
  · change a.1-z.1=p 0;omega
  · change a.2-z.2=p 1;omega

theorem anchorOrbitShifts_card {n:ℕ} (A:JointDegreeRep n) (a:Site):
    (anchorOrbitShifts A.val.val.val a).card≤n:=Finset.card_image_le.trans_eq A.val.property

theorem actualAnchorLowParentProjection (n:ℕ) (hn:0<n) (δ:ℝ) (a:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (ha:∀ B,a∉B→g B=0):
    homogeneousSqMass n (actualPhysicalBallProjection n hn δ g hg)≤
      (n:ℝ≥0∞)*volume (actualMomentumBall δ)*homogeneousSqMass n g:=by
  rw [homogeneousSqMass_joint n hn,homogeneousSqMass_joint n hn,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro A
  simp_rw [actualPhysicalBallProjection_orbit n hn δ g hg]
  let u:=physicalJointSeq n g hg A
  let s:=anchorOrbitShifts A.val.val.val a
  have hs:∀ p,p∉s→u p=0:=by
    intro p hp
    change g (jointPhysicalShift A p)=0
    exact ha _ fun hh=>hp (anchorOrbitShifts_mem A a p hh)
  apply (actualFiniteJointOrbitBallBound δ u s hs).trans
  exact mul_le_mul_right' (mul_le_mul_right' (by exact_mod_cast anchorOrbitShifts_card A a) _) _

#print axioms anchorOrbitShifts_mem
#print axioms actualAnchorLowParentProjection
end
end ASEPTwoPin
