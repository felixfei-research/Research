import ASEPFiniteRangeActualConvexSubdivision
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangePositiveOnUnit (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (hp:∀z,0≤p z) (hunit:∀z∈asepFiniteRangeUnitSupport,0<p z):
    0<∑i∈D,p i:=by
  apply Finset.sum_pos' (fun i _=>hp i)
  exact ⟨(1,0),hD (by decide),hunit _ (by decide)⟩

theorem asepFiniteRangeReflectedPositiveOnUnit (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (hp:∀z,0≤p z) (hunit:∀z∈asepFiniteRangeUnitSupport,0<p z):
    0<∑i∈D.image (fun z=>-z),p (-i):=by
  apply Finset.sum_pos' (fun i _=>hp _)
  refine ⟨(-1,0),Finset.mem_image.mpr ⟨(1,0),hD (by decide),by decide⟩,?_⟩
  exact hunit _ (by decide)

def asepFiniteRangeMatchedRateData (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p k|/2<M):
    ASEPFiniteRangePositiveRate D where
  rate:=asepMatchedNearestRate (asepFiniteRangeRateMean D p) M
  nonneg z:=(asepMatchedNearestRatePositive _ _ hM z).1
  positive:=asepFiniteRangePositiveOnUnit D hD _ (fun z=>(asepMatchedNearestRatePositive _ _ hM z).1)
    (fun z=>(asepMatchedNearestRatePositive _ _ hM z).2)
  reflectedPositive:=asepFiniteRangeReflectedPositiveOnUnit D hD _ (fun z=>(asepMatchedNearestRatePositive _ _ hM z).1)
    (fun z=>(asepMatchedNearestRatePositive _ _ hM z).2)

theorem asepFiniteRangeMatchedRateAxesPositive (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p k|/2<M):
    let q:=fun i=> (asepFiniteRangeMatchedRateData D hD p M hM).rate (asepFiniteRangeDirection i)
    (∀i,0<q i)∧(0<∑i:Fin 4,q i)∧0<q 0+q 1∧0<q 2+q 3:=by
  intro q
  have h:∀i,0<q i:=fun i=>(asepMatchedNearestRatePositive _ _ hM _).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact ⟨h,Finset.sum_pos (fun i _=>h i) Finset.univ_nonempty,add_pos (h 0) (h 1),add_pos (h 2) (h 3)⟩

theorem asepFiniteRangeMatchedRateGraph (ρ:ℝ) (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p k|/2<M):
    let c:=asepFiniteRangeMatchedRateData D hD p M hM
    (actualPalmCylinderGraph ρ (fun i=>c.rate (asepFiniteRangeDirection i))).topologicalClosure=
      (asepFiniteRangeCylinderGraph ρ D c.rate).topologicalClosure:=by
  intro c
  rw [asepFiniteRangeNearestZeroExtensionGraph ρ D hD c.rate
    (fun z _ hz=>asepMatchedNearestRateSupport _ _ z hz)]

#print axioms asepFiniteRangeMatchedRateData
#print axioms asepFiniteRangeMatchedRateAxesPositive
#print axioms asepFiniteRangeMatchedRateGraph
end
end ASEPTwoPin
