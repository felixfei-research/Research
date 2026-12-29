import ASEPActualDegreeOneBulkPhysicalPairIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneShiftAnySingleton (q:Fin 2→ℤ) (v:Site):
    jointShiftCloud q {v}={(q 0,q 1)+v}:=by
  rcases v with ⟨x,y⟩
  unfold jointShiftCloud horizontalShiftCloud verticalShiftCloud
  simp only [Finset.map_singleton,Equiv.toEmbedding_apply]
  simp [verticalShiftEquiv,horizontalShiftEquiv,verticalShiftSite,horizontalShiftSite,Prod.mk_add_mk,add_comm]

theorem actualDegreeOneShiftPair (q:Fin 2→ℤ) (v:Site):
    jointShiftCloud q {(0,0),v}={(q 0,q 1),(q 0,q 1)+v}:=by
  rcases v with ⟨x,y⟩
  unfold jointShiftCloud horizontalShiftCloud verticalShiftCloud
  simp [verticalShiftEquiv,horizontalShiftEquiv,verticalShiftSite,horizontalShiftSite,Prod.mk_add_mk,add_comm]

theorem actualDegreeOneHomogeneousPairIdentity (v:Site) (hv:v≠0) (u:JointOrbitSeq) (g:Finset Site→ℂ):
    actualBulkPhysicalPairing 1 v (actualDegreeOneCloudCoeff u) g=
      -(∑'a:Site,actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g a (a+v)):=by
  let B:ActualBulkChildPair 1 v:=⟨{(0,0),v},by
    constructor
    · rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hv)];simp
    · simp⟩
  unfold actualBulkPhysicalPairing
  rw [tsum_eq_single B]
  · have h1:({(0,0),v}:Finset Site).erase v={(0,0)}:=by
      ext x;simp
      constructor
      · tauto
      · intro h;subst x;exact ⟨Ne.symm hv,Or.inl rfl⟩
    have h2:({(0,0),v}:Finset Site).erase (0,0)={v}:=by have h:(0,0)≠v:=Ne.symm hv; simp [h]
    change (∑'q:Fin 2→ℤ,star (g (jointShiftCloud q {(0,0),v}))*(actualDegreeOneCloudCoeff u (jointShiftCloud q (({(0,0),v}:Finset Site).erase v))-actualDegreeOneCloudCoeff u (jointShiftCloud q (({(0,0),v}:Finset Site).erase (0,0)))))=_
    simp_rw [h1,h2,actualDegreeOneShiftAnySingleton,actualDegreeOneShiftPair,actualDegreeOneCloudCoeff_singleton]
    rw [←jointIndexEquiv.tsum_eq (fun a:Site=>actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g a (a+v)),←tsum_neg]
    apply tsum_congr
    intro q
    rw [show ((0,0):Site)=0 by rfl,add_zero]
    change star (g {(q 0,q 1),(q 0,q 1)+v})*(u (actualPalmSiteIndex (q 0,q 1))-u (actualPalmSiteIndex ((q 0,q 1)+v)))=_
    unfold actualDegreeOneBulkEdgeRaising
    change _= -(star (g {(q 0,q 1),(q 0,q 1)+v})*(u (actualPalmSiteIndex ((q 0,q 1)+v))-u (actualPalmSiteIndex (q 0,q 1))))
    ring
  · intro C h
    exact False.elim (h (Subtype.ext (actualDegreeOneBulkPairUnique v hv C)))

#print axioms actualDegreeOneHomogeneousPairIdentity
end
end ASEPTwoPin
