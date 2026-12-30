import ASEP1DDeterministicRootedLabel
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem ordinaryJump_destination (ζ:ℤ→Bool) (u v:ℤ):ordinaryJump ζ u v v=true:=by simp [ordinaryJump]
theorem ordinaryJump_departure (ζ:ℤ→Bool) (u v:ℤ) (h:u≠v):ordinaryJump ζ u v u=false:=by simp [ordinaryJump,h]
theorem orderArrowShift_spec (ζ:ℤ→Bool) (u z:ℤ) (h:labTwoSided ζ) (h0:ζ 0=true) (hu:ζ u=true) (hv:ζ (u+z)=false):
    ordinaryJump ζ u (u+z) (orderArrowShift ζ u z)=true∧
    orderedIntervalCount ζ 0 (orderArrowShift ζ u z)-jumpCurrent (orderArrowShift ζ u z) u (u+z)=0∧
    (∀x:ℤ,ordinaryJump ζ u (u+z) x=true→ orderedIntervalCount ζ 0 x-jumpCurrent x u (u+z)=0→x=orderArrowShift ζ u z):=by
  let ξ:=ordinaryJump ζ u (u+z)
  have hξ:=ordinaryJump_twoSided ζ u (u+z) h
  have hC:∀x:ℤ,orderedIntervalCount ξ 0 x-jumpCurrent 0 u (u+z)=orderedIntervalCount ζ 0 x-jumpCurrent x u (u+z):=by
    intro x
    have H:=localCutConservation ζ u (u+z) 0 x hu hv
    unfold ξ;omega
  obtain ⟨x,hx,huniq⟩:=shiftedLabel_unique ξ (u+z) (ordinaryJump_destination ζ u (u+z)) hξ (-jumpCurrent 0 u (u+z)) 0
  have he:∀y,ξ y=true→ orderedIntervalCount ζ 0 y-jumpCurrent y u (u+z)=0→y=x:=by
    intro y hy hL
    apply huniq y
    exact ⟨hy,by linarith [hC y]⟩
  have hxL:orderedIntervalCount ζ 0 x-jumpCurrent x u (u+z)=0:=by linarith [hx.2,hC x]
  have hOut:∀y:ℤ,y<min u (u+z)∨max u (u+z)<y→jumpCurrent y u (u+z)=0:=by
    intro y hy;rw [jumpCurrent_crossing_sign];split_ifs <;> omega
  have hShift:x=orderArrowShift ζ u z:=by
    unfold orderArrowShift
    by_cases H:0<min u (u+z)∨max u (u+z)<0
    · rw [if_pos H]
      symm
      apply he 0
      · unfold ξ ordinaryJump;rw [if_neg (by omega:0≠u+z),if_neg (by omega:0≠u),h0]
      · rw [orderedIntervalCount_same,hOut 0 H];ring
    · rw [if_neg H]
      have hX:x∈Finset.Icc (min u (u+z)) (max u (u+z)):=by
        rw [Finset.mem_Icc]
        by_contra hn
        have H':x<min u (u+z)∨max u (u+z)<x:=by omega
        have hocc:ζ x=true:=by
          have H0:=hx.1
          unfold ξ ordinaryJump at H0;rw [if_neg (by omega:x≠u+z),if_neg (by omega:x≠u)] at H0
          exact H0
        have hL:orderedIntervalCount ζ 0 x=0:=by linarith [hxL,hOut x H']
        obtain ⟨y,hy,hU⟩:=rootedLabel_unique ζ 0 h0 h 0
        have h1:=hU x ⟨hocc,hL⟩
        have h2:=hU 0 ⟨h0,orderedIntervalCount_same ζ 0⟩
        omega
      have hEx:∃y,orderArrowCandidate ζ u z y:=⟨x,hX,hx.1,hxL⟩
      rw [dif_pos hEx]
      symm
      exact he _ (Classical.choose_spec hEx).2.1 (Classical.choose_spec hEx).2.2
  rw [←hShift]
  exact ⟨hx.1,hxL,he⟩
theorem ordinaryJump_reverse (ζ:ℤ→Bool) (u v:ℤ) (hu:ζ u=true) (hv:ζ v=false):
    ordinaryJump (ordinaryJump ζ u v) v u=ζ:=by
  funext x
  unfold ordinaryJump
  by_cases hu':x=u
  · subst x;simp [hu]
  · by_cases hv':x=v
    · subst x;simp [hu',hv]
    · simp [hu',hv']
theorem jumpCurrent_reverse (x u v:ℤ):jumpCurrent x v u= -jumpCurrent x u v:=by unfold jumpCurrent;ring
theorem orderArrowUpdate_inverse (η:ℤ→Bool) (u z:ℤ) (h:labTwoSided η)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    let d:=orderArrowShift (palmOccupation η) u z
    let θ:=orderArrowUpdate η u z
    palmOccupation θ (u+z-d)=true∧palmOccupation θ (u-d)=false∧
      orderArrowShift (palmOccupation θ) (u+z-d) (-z)= -d∧
      orderArrowUpdate θ (u+z-d) (-z)=η:=by
  dsimp only
  let ζ:=palmOccupation η
  let d:=orderArrowShift ζ u z
  let ξ:=ordinaryJump ζ u (u+z)
  let θ:=orderArrowUpdate η u z
  have hζ:=palmOccupation_twoSided η h
  have h0:ζ 0=true:=by simp [ζ,palmOccupation]
  have H:=orderArrowShift_spec ζ u z hζ h0 hu hv
  have hθ:θ=rootedEnv ξ d:=by unfold θ orderArrowUpdate;rw [if_pos ⟨hu,hv⟩];rfl
  have hP:palmOccupation θ=fun x=>ξ (d+x):=by rw [hθ];exact funext (rootedEnv_palm ξ d H.1)
  have hθI:labTwoSided θ:=by rw [hθ];exact rootedEnv_twoSided _ _ (ordinaryJump_twoSided ζ u (u+z) hζ)
  have hηI:labTwoSided (palmOccupation θ):=palmOccupation_twoSided θ hθI
  have hne:u≠u+z:=by intro he;rw [←he,hu] at hv;contradiction
  have hU:palmOccupation θ (u+z-d)=true:=by rw [hP];dsimp only;rw [show d+(u+z-d)=u+z by omega];exact ordinaryJump_destination _ _ _
  have hV:palmOccupation θ (u+z-d+ -z)=false:=by rw [hP];dsimp only;rw [show d+(u+z-d+ -z)=u by omega];exact ordinaryJump_departure _ _ _ hne
  have hrev:ordinaryJump (palmOccupation θ) (u+z-d) (u+z-d+ -z)=fun x=>ζ (d+x):=by
    funext x;rw [hP,ordinaryJump_translate]
    change ordinaryJump ξ (u+z) (u+z+ -z) (d+x)=_
    rw [show u+z+ -z=u by omega,ordinaryJump_reverse ζ u (u+z) hu hv]
  have hc:orderedIntervalCount (palmOccupation θ) 0 (-d)-jumpCurrent (-d) (u+z-d) (u+z-d+ -z)=0:=by
    rw [hP,orderedIntervalCount_translate,add_zero,add_neg_cancel]
    have hC:=localCutConservation ζ u (u+z) 0 d hu hv
    have hC':orderedIntervalCount ξ 0 d=jumpCurrent 0 u (u+z):=by
      have H0:orderedIntervalCount ζ 0 d-jumpCurrent d u (u+z)=0:=H.2.1
      change orderedIntervalCount ξ 0 d-orderedIntervalCount ζ 0 d=jumpCurrent 0 u (u+z)-jumpCurrent d u (u+z) at hC
      omega
    have hA:=orderedIntervalCount_add ξ 0 d 0
    rw [orderedIntervalCount_same] at hA
    have hJ:=jumpCurrent_translate d (-d) (u+z-d) (u+z-d+ -z)
    rw [add_neg_cancel,show d+(u+z-d)=u+z by omega,show d+(u+z-d+ -z)=u by omega,jumpCurrent_reverse] at hJ
    omega
  have hS:=orderArrowShift_spec (palmOccupation θ) (u+z-d) (-z) hηI (by simp [palmOccupation]) hU hV
  have hD:-d=orderArrowShift (palmOccupation θ) (u+z-d) (-z):=hS.2.2 _ (by rw [hrev];dsimp only;rw [add_neg_cancel];exact h0) hc
  change palmOccupation θ (u+z-d)=true∧palmOccupation θ (u-d)=false∧_∧_
  refine ⟨hU,by simpa [show u+z-d+ -z=u-d by omega] using hV,hD.symm,?_⟩
  change orderArrowUpdate θ (u+z-d) (-z)=η
  have he:orderArrowUpdate θ (u+z-d) (-z)=(fun x=>ordinaryJump (palmOccupation θ) (u+z-d) (u+z-d+ -z) (orderArrowShift (palmOccupation θ) (u+z-d) (-z)+unsqueeze x)):=by
    unfold orderArrowUpdate;rw [if_pos ⟨hU,hV⟩]
  rw [he]
  funext x
  dsimp only
  rw [←hD,hrev]
  simp [ζ,show d+(-d+unsqueeze x)=unsqueeze x by omega,palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze]
#print axioms ordinaryJump_destination
#print axioms ordinaryJump_departure
#print axioms orderArrowShift_spec
#print axioms ordinaryJump_reverse
#print axioms jumpCurrent_reverse
#print axioms orderArrowUpdate_inverse
end
end ASEP1D
