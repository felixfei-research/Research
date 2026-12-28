import ASEPActualDegreeOneCloudMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualDegreeOneCloudNeighborEnergy (u:JointOrbitSeq) (x:Site):
  (∑e∈actualReferenceActiveEdges ({x}:Finset Site),
    ENNReal.ofReal (‖actualDegreeOneCloudCoeff u {x}-actualDegreeOneCloudCoeff u (swapSet e.1 e.2 {x})‖^2))
  ≤2*∑i:Fin 4,ENNReal.ofReal (‖u (actualPalmSiteIndex x)-u (actualPalmSiteIndex (neighborAt x i))‖^2):=by
  let F:Site×Site→ℝ≥0∞:=fun e=>ENNReal.ofReal (‖actualDegreeOneCloudCoeff u {x}-actualDegreeOneCloudCoeff u (swapSet e.1 e.2 {x})‖^2)
  change (∑e∈actualReferenceActiveEdges {x},F e)≤_
  have hsub:actualReferenceActiveEdges ({x}:Finset Site)⊆incidentEdges x:=by
    intro e he
    unfold actualReferenceActiveEdges at he
    simpa using (Finset.mem_filter.mp he).1
  apply (Finset.sum_le_sum_of_subset hsub).trans
  unfold incidentEdges
  have hU:(∑e∈(neighborSites x).image (fun y=>(x,y)) ∪ (neighborSites x).image (fun y=>(y,x)),F e)≤
    (∑e∈(neighborSites x).image (fun y=>(x,y)),F e)+(∑e∈(neighborSites x).image (fun y=>(y,x)),F e):=by
    rw [←Finset.sum_union_inter]
    exact le_self_add
  apply hU.trans
  have hh (y:Site):F (x,y)=ENNReal.ofReal (‖u (actualPalmSiteIndex x)-u (actualPalmSiteIndex y)‖^2):=by
    dsimp [F]
    have he:swapSet x y ({x}:Finset Site)={y}:=by simp [swapSet]
    rw [he,actualDegreeOneCloudCoeff_singleton,actualDegreeOneCloudCoeff_singleton]
  have hh' (y:Site):F (y,x)=F (x,y):=by simp [F,swapSet_symm]
  rw [Finset.sum_image (by intro a _ b _ h;exact congrArg Prod.snd h),
      Finset.sum_image (by intro a _ b _ h;exact congrArg Prod.fst h)]
  simp_rw [hh',hh]
  rw [←two_mul]
  apply mul_le_mul_left'
  unfold neighborSites
  rw [Finset.sum_image]
  intro a _ b _ h
  fin_cases a <;> fin_cases b <;> simp [neighborAt,Prod.ext_iff] at h ⊢ <;> omega

theorem actualDegreeOneCloudReferenceBound (u:JointOrbitSeq):
    complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≤
    2*∑' x:Site,∑i:Fin 4,ENNReal.ofReal (‖u (actualPalmSiteIndex x)-u (actualPalmSiteIndex (neighborAt x i))‖^2):=by
  rw [actualReferenceFiniteEnergy]
  let S:Set (Finset Site):={B|B.card=1}
  let F:Finset Site→ℝ≥0∞:=fun B=>if B.card=1 then ∑e∈actualReferenceActiveEdges B,ENNReal.ofReal (‖actualDegreeOneCloudCoeff u B-actualDegreeOneCloudCoeff u (swapSet e.1 e.2 B)‖^2) else 0
  have hs:Function.support F⊆S:=by
    intro B h
    by_contra hh
    exact h (if_neg hh)
  change ∑' B,F B≤_
  rw [←tsum_subtype_eq_of_support_subset hs]
  change (∑' B:{B:Finset Site // B.card=1},F B.val)≤_
  rw [←actualDegreeOneCloudEquiv.tsum_eq (fun B:{B:Finset Site // B.card=1}=>F B.val)]
  have h (k:Fin 2→ℤ):F (actualDegreeOneCloudEquiv k).val≤
      2*∑i:Fin 4,ENNReal.ofReal (‖u (actualPalmSiteIndex (k 0,k 1))-u (actualPalmSiteIndex (neighborAt (k 0,k 1) i))‖^2):=by
    change F {(k 0,k 1)}≤_
    unfold F
    rw [if_pos (by simp)]
    exact actualDegreeOneCloudNeighborEnergy u _
  apply (ENNReal.tsum_le_tsum h).trans_eq
  rw [ENNReal.tsum_mul_left]
  congr 1
  let e:(Fin 2→ℤ)≃Site:=Equiv.ofBijective (fun k=>(k 0,k 1)) (by
    constructor
    · intro a b h;funext i;fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro x;exact ⟨actualPalmSiteIndex x,rfl⟩)
  exact e.tsum_eq (fun x:Site=>∑i:Fin 4,ENNReal.ofReal (‖u (actualPalmSiteIndex x)-u (actualPalmSiteIndex (neighborAt x i))‖^2))

#print axioms actualDegreeOneCloudNeighborEnergy
#print axioms actualDegreeOneCloudReferenceBound
end
end ASEPTwoPin
