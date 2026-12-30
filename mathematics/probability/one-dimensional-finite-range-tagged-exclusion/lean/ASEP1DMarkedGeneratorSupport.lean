import ASEP1DMarkedGeneratorBounds
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedArrowUpdate_supportPhysical (R L:ℤ) (hL:0≤L) (u z:ℤ) (hz:z≠0) (hU:|u|≤R+L) (hZ:|z|≤L)
    (η ξ:ℤ→Bool) (h:∀x:ℤ,|x|≤R+2*L→palmOccupation η x=palmOccupation ξ x):
    ∀x,|x|≤R→palmOccupation (markedArrowUpdate u z η) x=palmOccupation (markedArrowUpdate u z ξ) x:=by
  have hV:|u+z|≤R+2*L:=(abs_add_le _ _).trans (by linarith)
  have hG:η∈orderArrowGateSet u z↔ξ∈orderArrowGateSet u z:=by
    unfold orderArrowGateSet
    simp only [Set.mem_setOf_eq,h u (by omega),h (u+z) hV]
  intro x hx
  by_cases he:η∈orderArrowGateSet u z
  · have he':ξ∈orderArrowGateSet u z:=hG.mp he
    rw [markedPhysicalArrow_rooted η u z hz he.1 he.2,markedPhysicalArrow_rooted ξ u z hz he'.1 he'.2]
    rw [rootedEnv_palm _ _ (physicalTagNewRank_label η u z hz he.1 he.2).1,rootedEnv_palm _ _ (physicalTagNewRank_label ξ u z hz he'.1 he'.2).1]
    have hy:|(if u=0 then z else 0)+x|≤R+2*L:=by
      apply (abs_add_le _ _).trans
      split_ifs <;> simp_all <;> omega
    unfold ordinaryJump
    split_ifs at hy ⊢ <;> first | rfl | exact h _ hy
  · rw [markedArrow_rejected η u z hz he,markedArrow_rejected ξ u z hz (fun H=>he (hG.mpr H))]
    exact h x (by omega)
theorem markedEnvGenerator_support (S:Finset ℤ) (p:ℤ→ℝ) (hS0:0∉S) (R L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    orderPhysicalSupport (R+2*L) (markedEnvGenerator S p R L F):=by
  intro η ξ h
  have he:F η=F ξ:=hF _ _ fun x hx=>h x (by omega)
  unfold markedEnvGenerator
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [he]
  congr 1
  apply hF
  exact markedArrowUpdate_supportPhysical R L hL u z (fun h=>hS0 (h ▸ hz)) (by rw [abs_le];exact Finset.mem_Icc.mp hu) (hZ z hz) η ξ h
#print axioms markedArrowUpdate_supportPhysical
#print axioms markedEnvGenerator_support
end
end ASEP1D
