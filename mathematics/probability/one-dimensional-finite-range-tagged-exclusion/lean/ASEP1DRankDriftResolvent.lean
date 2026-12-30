import ASEP1DLineTrueResolvent
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem rankDrift_physicalSupport (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L):
    orderPhysicalSupport (2*L) (rankDrift S p):=by
  intro η ξ h
  rw [rankDrift_arrowSum S p hS η,rankDrift_arrowSum S p hS ξ]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hU:|u|≤|z|:=by unfold orderShiftRange at hu;rw [Finset.mem_Icc,←abs_le] at hu;exact hu
  have hV:|u+z|≤2*L:=(abs_add_le _ _).trans (by linarith [hZ z hz])
  have hG:η∈orderArrowGateSet u z↔ξ∈orderArrowGateSet u z:=by
    unfold orderArrowGateSet
    simp only [Set.mem_setOf_eq,h u (by linarith [hZ z hz]),h (u+z) hV]
  unfold markedRankLocal
  rw [if_congr hG rfl rfl]
  split_ifs with hg
  · congr 1
    unfold ordinaryRankIncrement
    by_cases hu0:u=0
    · subst u
      simp only [if_true,zero_add]
      have H:strictBetweenCount (palmOccupation η) 0 z=strictBetweenCount (palmOccupation ξ) 0 z:=by
        unfold strictBetweenCount
        apply Finset.sum_congr rfl
        intro x hx
        have HB:=Finset.mem_Ioo.mp hx
        have hzB:=abs_le.mp (hZ z hz)
        have Hx:|x|≤2*L:=by rw [abs_le];omega
        simp only [occupationInt,h x Hx]
      rw [H]
    · rw [if_neg (Ne.symm hu0),if_neg (Ne.symm hu0)]
  · rfl
def rankDriftCylinderVector (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L):LineCylinderSpace:=
  ⟨rankDrift S p,rankDrift_measurable S p,⟨rankDriftBound S p,rankDrift_bound S p hp⟩,2*L,by omega,rankDrift_physicalSupport S hS p L hL hZ⟩
theorem actualRankDrift_resolventExists (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (lam:ℝ) (hlam:0<lam):
    ∃a∈(lineGeneratorGraph true S hS p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure,
      lam•a.1-a.2=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L (by omega) hZ):=by
  let f:=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L (by omega) hZ)
  exact lineTrueResolvent_exists true S hS ρ hρ hρ1 p hp hpos L hL hZ lam hlam f (Submodule.le_topologicalClosure _ ⟨_,rfl⟩)
theorem lineGraphCylinderApproximation (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    ∃F:ℕ→LineCylinderSpace,Tendsto (fun n=>(lineCylinderToLp ρ hρ hρ1 (F n),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n)))) atTop (𝓝 a):=by
  obtain ⟨f,hf,hlim⟩:=mem_closure_iff_seq_limit.mp ha
  let F:=fun n=>(hf n).choose
  have H:∀n,(lineCylinderToLp ρ hρ hρ1 (F n),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n)))=f n:=fun n=>(hf n).choose_spec
  exact ⟨F,by simpa only [H] using hlim⟩
#print axioms rankDrift_physicalSupport
#print axioms rankDriftCylinderVector
#print axioms actualRankDrift_resolventExists
#print axioms lineGraphCylinderApproximation
end
end ASEP1D
