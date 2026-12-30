import ASEP1DMarkedSignedPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem markedArrow_signedUniformSimulation (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (u z:ℤ) (hz:z≠0):
    ∃B:ℤ,∃N:ℕ,0≤B∧∀η:ℤ→Bool,∃n≤N,SignedMarkedPath S p B n η (markedArrowUpdate u z η):=by
  by_cases hu:u=0
  · subst u
    obtain ⟨B,N,hB,H⟩:=absoluteMarkedTagSwap_uniform S p hgen hdiv 0 z
    refine ⟨2*B,N,by omega,?_⟩
    intro η
    by_cases hg:η∈orderArrowGateSet 0 z
    · have hg1:palmOccupation η 0=true:=by simp [palmOccupation]
      have hg2:palmOccupation η z=false:=by have H:=hg.2;simpa using H
      let ξ:=labOccupation 0 η
      have H1:=H ξ (by simpa [ξ,labOccupation] using hg1) (by simpa [ξ,labOccupation] using hg2)
      obtain ⟨n,hn,hPath⟩:=H1
      have P:=absoluteMarkedBoundedPath_palm S p B hPath (by simpa using hB)
      -- Bridge the pseudo arrow without requiring it to be a true positive-rate edge.
      have hOcc:ξ 0=true:=by simpa [ξ,labOccupation] using hg1
      have hGate:η (squeeze z)=false:=by simpa [palmOccupation,hz] using hg2
      have Hlab:labOccupation z (tagUpdate z η)=ξ ∘ Equiv.swap 0 z:=by
        funext x
        have H0:=acceptedTagLabUpdate 0 z hz η hGate x
        simp only [zero_add] at H0
        rw [H0]
        by_cases hx:x=0
        · subst x;simp [hz,Ne.symm hz,ξ,labOccupation,palmOccupation,hGate]
        by_cases hxz:x=z
        · subst x;simp [hz,ξ,labOccupation,palmOccupation]
        simp [hx,hxz,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hx hxz,ξ]
      have E:absolutePalm (z,ξ ∘ Equiv.swap 0 z)=tagUpdate z η:=by rw [←Hlab,absolutePalm_lab]
      rw [show absolutePalm (0,ξ)=η by exact absolutePalm_lab 0 η,E] at P
      exact ⟨n,hn,by simpa [markedArrowUpdate] using P⟩
    · exact ⟨0,Nat.zero_le _,by rw [markedArrow_rejected η 0 z hz hg];exact .nil _⟩
  · by_cases hv:u+z=0
    · refine ⟨0,0,le_rfl,?_⟩
      intro η
      have h:η∉orderArrowGateSet u z:=by intro H;have H1:=H.2;rw [hv] at H1;simp [palmOccupation] at H1
      exact ⟨0,le_rfl,by rw [markedArrow_rejected η u z hz h];exact .nil _⟩
    obtain ⟨B,N,hB,H⟩:=absoluteMarkedUnmarkedSwap_uniform S p hgen hdiv 0 u (u+z) hu hv
    refine ⟨2*B,N,by omega,?_⟩
    intro η
    by_cases hg:η∈orderArrowGateSet u z
    · have hg1:palmOccupation η u=true:=hg.1
      have hg2:palmOccupation η (u+z)=false:=hg.2
      let ξ:=labOccupation 0 η
      obtain ⟨n,hn,hPath⟩:=H ξ (by simp [ξ,labOccupation,palmOccupation])
      have P:=absoluteMarkedBoundedPath_palm S p B hPath (by simpa using hB)
      have hG:bulkGate z u η=true:=by
        have H1:η (squeeze u)=true:=by simpa [palmOccupation,hu] using hg1
        have H2:η (squeeze (u+z))=false:=by simpa [palmOccupation,hv] using hg2
        simp [bulkGate,hu,show u≠ -z by omega,H1,H2]
      have Hlab:labOccupation 0 (bulkUpdate z u η)=ξ ∘ Equiv.swap u (u+z):=by
        funext r
        unfold labOccupation
        simp only [sub_zero]
        rw [acceptedBulkOccupation z u r hz _ hG]
        by_cases hr:r=u
        · subst r;simp [ξ,labOccupation,hg2]
        by_cases hr':r=u+z
        · subst r;simp [hr,ξ,labOccupation,hg1]
        simp [hr,hr',ξ,labOccupation,Equiv.swap_apply_of_ne_of_ne hr hr']
      have E:absolutePalm (0,ξ ∘ Equiv.swap u (u+z))=bulkUpdate z u η:=by rw [←Hlab,absolutePalm_lab]
      rw [show absolutePalm (0,ξ)=η by exact absolutePalm_lab 0 η,E] at P
      exact ⟨n,hn,by simpa [markedArrowUpdate,hu] using P⟩
    · exact ⟨0,Nat.zero_le _,by rw [markedArrow_rejected η u z hz hg];exact .nil _⟩
#print axioms markedArrow_signedUniformSimulation
end
end ASEP1D
