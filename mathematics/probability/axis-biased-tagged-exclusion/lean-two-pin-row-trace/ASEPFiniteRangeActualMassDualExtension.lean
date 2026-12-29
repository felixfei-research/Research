import ASEPFiniteRangeActualResolventLinear
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeActualDualSourceInclusion (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    asepFiniteRangeActualDualSourceCore ρ hρ hρ1 D hD p hp hpos→L[ℂ]
      asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos:=
  (asepFiniteRangeActualDualSourceCore ρ hρ hρ1 D hD p hp hpos).subtypeL

theorem asepFiniteRangeActualDualSourceInclusionDense (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)):
    DenseRange (asepFiniteRangeActualDualSourceInclusion ρ hρ hρ1 D hD p hp hpos):=by
  show Dense (Set.range (asepFiniteRangeActualDualSourceInclusion ρ hρ hρ1 D hD p hp hpos))
  have he:Set.range (asepFiniteRangeActualDualSourceInclusion ρ hρ hρ1 D hD p hp hpos)=
    {b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos|∃f:GlobalCloudL2,∀g:asepFiniteRangeCommonCylinderCore,
      inner ℂ f g.1=inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g)}:=by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.2
    · intro hy
      exact ⟨⟨y,hy⟩,rfl⟩
  rw [he]
  exact asepFiniteRangeActualDualSourcesDense ρ hρ hρ1 D hD p hp hpos hD' hpos'

def asepFiniteRangeActualScaledDualResolventCLM (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam):
    asepFiniteRangeActualDualSourceCore ρ hρ hρ1 D hD p hp hpos→L[ℂ]
      (GlobalCloudL2×asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos):=
  (asepFiniteRangeActualScaledDualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam).mkContinuous 2
    (asepFiniteRangeActualScaledDualResolventBound ρ hρ hρ1 D hD p hp hpos lam hlam)

def asepFiniteRangeActualFullEnergyDualResolvent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (lam:ℝ) (hlam:0<lam):
    asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos→L[ℂ]
      (GlobalCloudL2×asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos):=by
  let E:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos
  haveI:CompleteSpace E:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let j:=asepFiniteRangeActualDualSourceInclusion ρ hρ hρ1 D hD p hp hpos
  have hj:Isometry j:=Isometry.of_dist_eq fun x y=>rfl
  exact (asepFiniteRangeActualScaledDualResolventCLM ρ hρ hρ1 D hD p hp hpos lam hlam).extend j
    (asepFiniteRangeActualDualSourceInclusionDense ρ hρ hρ1 D hD p hp hpos hD' hpos') hj.isUniformInducing

theorem asepFiniteRangeActualFullEnergyDualResolventEq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (lam:ℝ) (hlam:0<lam)
    (b:asepFiniteRangeActualDualSourceCore ρ hρ hρ1 D hD p hp hpos):
    asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam b.1=
      asepFiniteRangeActualScaledDualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam b:=by
  unfold asepFiniteRangeActualFullEnergyDualResolvent
  rw [show b.1=asepFiniteRangeActualDualSourceInclusion ρ hρ hρ1 D hD p hp hpos b by rfl,ContinuousLinearMap.extend_eq]
  rfl

theorem asepFiniteRangeActualFullEnergyDualResolventBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (lam:ℝ) (hlam:0<lam):
    ‖asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam‖≤2:=by
  let A:=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro b
  have hd:=asepFiniteRangeActualDualSourceInclusionDense ρ hρ hρ1 D hD p hp hpos hD' hpos' b
  have hc:IsClosed {x|‖A x‖≤2*‖x‖}:=isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)
  apply (closure_minimal _ hc) hd
  rintro _ ⟨u,rfl⟩
  change ‖A u.1‖≤2*‖u.1‖
  unfold A
  rw [asepFiniteRangeActualFullEnergyDualResolventEq]
  exact asepFiniteRangeActualScaledDualResolventBound ρ hρ hρ1 D hD p hp hpos lam hlam u

#print axioms asepFiniteRangeActualDualSourceInclusionDense
#print axioms asepFiniteRangeActualFullEnergyDualResolventEq
#print axioms asepFiniteRangeActualFullEnergyDualResolventBound
end
end ASEPTwoPin
