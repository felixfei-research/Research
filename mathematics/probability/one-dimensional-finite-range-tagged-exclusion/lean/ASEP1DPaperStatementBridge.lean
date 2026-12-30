import ASEP1DOrdinaryTaggedPaperFinal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem paperSymmetricGeneration (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z∈S,0≤p z):
    AddSubgroup.closure {z:ℤ|0<lineKernelZeroExtend S p z+lineKernelZeroExtend S p (-z)}=
      AddSubgroup.closure (labPositiveSteps S p):=by
  let q:=lineKernelZeroExtend S p
  have hq:=lineKernelZeroExtend_nonneg S p hp
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change 0<q z+q (-z) at hz
    have H:0<q z∨0<q (-z):=by by_contra h;push_neg at h;linarith
    have hMem(x:ℤ)(hx:0<q x):x∈labPositiveSteps S p:=by
      unfold q lineKernelZeroExtend at hx
      split_ifs at hx with h
      · exact ⟨h,hx⟩
      · exact False.elim (lt_irrefl 0 hx)
    rcases H with h|h
    · exact AddSubgroup.subset_closure (hMem _ h)
    · simpa using (AddSubgroup.closure (labPositiveSteps S p)).neg_mem (AddSubgroup.subset_closure (hMem _ h))
  · apply (AddSubgroup.closure_le _).mpr
    intro z hz
    have h:0<q z:=by unfold q lineKernelZeroExtend;rw [if_pos hz.1];exact hz.2
    apply AddSubgroup.subset_closure
    exact add_pos_of_pos_of_nonneg h (hq (-z))
theorem horizontalJ1PathCost (x y:ASEPJ1Path)(hx:∀t,x.eval 1 t=0)(hy:∀t,y.eval 1 t=0)
    (l:ASEPJ1TimeChange):
    asepJ1PathCost x y l=⨆t:ASEPBrownianInterval,ENNReal.ofReal |x.eval 0 t-y.eval 0 (l t)|:=by
  unfold asepJ1PathCost
  apply le_antisymm
  · apply iSup_le
    intro k
    fin_cases k
    · rfl
    · change (⨆t:ASEPBrownianInterval,ENNReal.ofReal |x.eval 1 t-y.eval 1 (l t)|)≤_
      simp_rw [hx,hy,sub_self,abs_zero,ENNReal.ofReal_zero]
      simp
  · exact le_iSup (fun k:Fin 2=>⨆t:ASEPBrownianInterval,ENNReal.ofReal |x.eval k t-y.eval k (l t)|) 0
theorem horizontalJ1RawDistance (x y:ASEPJ1Path)(hx:∀t,x.eval 1 t=0)(hy:∀t,y.eval 1 t=0):
    asepJ1RawDistance x y=⨅l:ASEPJ1TimeChange,max (asepJ1TimeCost l) (⨆t:ASEPBrownianInterval,ENNReal.ofReal |x.eval 0 t-y.eval 0 (l t)|):=by
  unfold asepJ1RawDistance asepJ1Cost
  simp_rw [horizontalJ1PathCost x y hx hy]
#print axioms paperSymmetricGeneration
#print axioms horizontalJ1PathCost
#print axioms horizontalJ1RawDistance
end
end ASEP1D
