import ASEP1DRelativeBulkWeightedCompensation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem orderArrowIncrement_support (R L:ℤ) (hR:0≤R) (hL:0≤L) (u z:ℤ) (hz:|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    orderPhysicalSupport (R+2*L) (fun η=>F (orderArrowUpdate η u z)-F η):=by
  intro η ξ h
  dsimp only
  by_cases hu:|u|≤R+L
  · have he:F η=F ξ:=hF _ _ fun x hx=>h x (by omega)
    rw [he]
    congr 1
    apply hF;intro x hx
    by_cases h0:x=0
    · subst x;simp [palmOccupation]
    · have hU:|u|≤R+L:=hu
      have hV:|u+z|≤R+2*L:=(abs_add_le _ _).trans (by linarith [hz])
      have hg1:palmOccupation η u=palmOccupation ξ u:=h u (by omega)
      have hg2:palmOccupation η (u+z)=palmOccupation ξ (u+z):=h _ hV
      have hg:(palmOccupation η u=true∧palmOccupation η (u+z)=false)↔(palmOccupation ξ u=true∧palmOccupation ξ (u+z)=false):=by rw [hg1,hg2]
      have hd:orderArrowShift (palmOccupation η) u z=orderArrowShift (palmOccupation ξ) u z:=by
        apply orderArrowShift_support
        intro y hy
        apply h
        rw [Finset.mem_Icc] at hy
        rw [abs_le] at hU hV ⊢
        omega
      unfold palmOccupation
      rw [if_neg h0,if_neg h0]
      unfold orderArrowUpdate
      by_cases H:palmOccupation η u=true∧palmOccupation η (u+z)=false
      · rw [if_pos H,if_pos (hg.mp H),←hd,unsqueeze_squeeze _ h0]
        let d:=orderArrowShift (palmOccupation η) u z
        have hD:|d|≤L:=(orderArrowShift_bound _ _ _).trans (hz)
        have hh:|d+x|≤R+2*L:=(abs_add_le _ _).trans (by omega)
        change ordinaryJump (palmOccupation η) u (u+z) (d+x)=ordinaryJump (palmOccupation ξ) u (u+z) (d+x)
        unfold ordinaryJump
        rw [h _ hh]
      · rw [if_neg H,if_neg (not_congr hg |>.mp H)]
        have HH:=h x (by omega:|x|≤R+2*L)
        simpa [palmOccupation,h0] using HH
  · have hfar:R+|z| < |u| :=by omega
    rw [orderArrowUpdate_farPhysical R F hF hR η u z hfar,orderArrowUpdate_farPhysical R F hF hR ξ u z hfar,sub_self,sub_self]
#print axioms orderArrowIncrement_support
end
end ASEP1D
