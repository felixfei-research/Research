import ASEP1DAmbientStationaryGapLaw
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem orderArrowUpdate_reroot (η:ℤ→Bool) (hη:labTwoSided η) (u z j:ℤ):
    orderReroot (orderArrowUpdate η u z) j=orderArrowUpdate (orderReroot η j) (u-orderPosition η j) z:=by
  let ζ:=palmOccupation η
  let X:=orderPosition η j
  let γ:=orderReroot η j
  have hζ:=palmOccupation_twoSided η hη
  have hX:ζ X=true:=orderPosition_occupied η hη.1 hη.2 j
  have hγP:palmOccupation γ=fun x=>ζ (X+x):=funext fun x=>orderReroot_palm η j hη.1 hη.2 x
  have hG: (ζ u=true∧ζ (u+z)=false)↔(palmOccupation γ (u-X)=true∧palmOccupation γ (u-X+z)=false):=by
    rw [hγP];dsimp only;rw [show X+(u-X)=u by omega,show X+(u-X+z)=u+z by omega]
  by_cases h:ζ u=true∧ζ (u+z)=false
  · let ξ:=ordinaryJump ζ u (u+z)
    let d:=orderArrowShift ζ u z
    let θ:=orderArrowUpdate η u z
    have hd:=orderArrowShift_spec ζ u z hζ (by simp [ζ,palmOccupation]) h.1 h.2
    have hθ:θ=rootedEnv ξ d:=by unfold θ orderArrowUpdate;rw [if_pos h];rfl
    have hξ:=ordinaryJump_twoSided ζ u (u+z) hζ
    have hθI:labTwoSided θ:=by rw [hθ];exact rootedEnv_twoSided ξ d hξ
    have hθP:palmOccupation θ=fun x=>ξ (d+x):=by rw [hθ];exact funext (rootedEnv_palm ξ d hd.1)
    let Y:=d+orderPosition θ j
    have hY:ξ Y=true:=by
      have H:=orderPosition_occupied θ hθI.1 hθI.2 j
      rwa [hθP] at H
    have hYj:orderedIntervalCount ξ d Y=j:=by
      have H:=orderPosition_count θ hθI.1 hθI.2 j
      rw [hθP,orderedIntervalCount_translate,add_zero] at H
      exact H
    let d':=orderArrowShift (palmOccupation γ) (u-X) z
    let Z:=X+d'
    have hγI:labTwoSided γ:=⟨orderReroot_unboundedRight η j hη.1 hη.2,orderReroot_unboundedLeft η j hη.1 hη.2⟩
    have hγG:=hG.mp h
    have hd':=orderArrowShift_spec (palmOccupation γ) (u-X) z (palmOccupation_twoSided γ hγI) (by simp [palmOccupation]) hγG.1 hγG.2
    have htrans:∀x,ordinaryJump (palmOccupation γ) (u-X) (u-X+z) x=ξ (X+x):=by
      intro x;rw [hγP,ordinaryJump_translate]
    have hZ:ξ Z=true:=by exact (htrans d').symm.trans hd'.1
    have hXd:orderedIntervalCount ζ X Z-jumpCurrent Z u (u+z)=0:=by
      have H:orderedIntervalCount (palmOccupation γ) 0 d'-jumpCurrent d' (u-X) (u-X+z)=0:=hd'.2.1
      have HC:orderedIntervalCount (palmOccupation γ) 0 d'=orderedIntervalCount ζ X Z:=by
        conv_lhs => rw [hγP,orderedIntervalCount_translate,add_zero]
      have HJ:=jumpCurrent_translate X d' (u-X) (u-X+z)
      rw [show X+(u-X)=u by omega,show X+(u-X+z)=u+z by omega] at HJ
      rw [HC,←HJ] at H
      exact H
    have hZj:orderedIntervalCount ξ d Z=j:=by
      have HX:orderedIntervalCount ζ 0 X=j:=orderPosition_count η hη.1 hη.2 j
      have HA:=orderedIntervalCount_add ζ 0 X Z
      have HB:=localCutConservation ζ u (u+z) d Z h.1 h.2
      have HC:=orderedIntervalCount_add ζ 0 d Z
      have HD:orderedIntervalCount ζ 0 d-jumpCurrent d u (u+z)=0:=hd.2.1
      change orderedIntervalCount ξ d Z-orderedIntervalCount ζ d Z=jumpCurrent d u (u+z)-jumpCurrent Z u (u+z) at HB
      omega
    obtain ⟨x,hx,huniq⟩:=rootedLabel_unique ξ d hd.1 hξ j
    have hYZ:Y=Z:=(huniq Y ⟨hY,hYj⟩).trans (huniq Z ⟨hZ,hZj⟩).symm
    funext x
    change orderReroot θ j x=orderArrowUpdate γ (u-X) z x
    rw [orderReroot,hθP,orderArrowUpdate,if_pos hγG,htrans]
    dsimp only
    change ξ (d+(orderPosition θ j+unsqueeze x))=ξ (X+(d'+unsqueeze x))
    congr 1
    unfold Y Z at hYZ
    omega
  · have H:orderArrowUpdate η u z=η:=if_neg h
    have h':¬(palmOccupation γ (u-X)=true∧palmOccupation γ (u-X+z)=false):=fun H=>h (hG.mpr H)
    rw [H]
    change γ=orderArrowUpdate γ (u-X) z
    exact (if_neg h').symm
#print axioms orderArrowUpdate_reroot
end
end ASEP1D
