import ASEPFiniteRangeUniformStrongDenseExtension
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeNearestBaseFullDualKV (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (q:Fin 4→ℝ) (D:Finset Site)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hD:∀z∈D,z≠0) (hpos:0<∑i∈D,p i) (hqpos:0<∑i:Fin 4,q i)
    (hx:0<q 0+q 1) (hy:0<q 2+q 3)
    (hEq:(actualPalmCylinderGraph ρ q).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i))
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n) (h0:Tendsto lam atTop (𝓝 0))
    (b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos):
    ∃u:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos,
      Tendsto (fun n=>asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' (lam n) (hlam n) b) atTop (𝓝 (0,u)):=by
  let E:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos
  let j:=asepFiniteRangeActualDualSourceInclusion ρ hρ hρ1 D hD p hp hpos
  let A(n:ℕ):=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' (lam n) (hlam n)
  haveI:CompleteSpace E:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine asepUniformStrongDenseExtension (Set.range j) (asepFiniteRangeActualDualSourceInclusionDense ρ hρ hρ1 D hD p hp hpos hD' hpos') A 2
    (by norm_num) (fun n=>asepFiniteRangeActualFullEnergyDualResolventBound ρ hρ hρ1 D hD p hp hpos hD' hpos' (lam n) (hlam n)) ?_ b
  rintro _ ⟨v,rfl⟩
  obtain ⟨u,hu⟩:=asepFiniteRangeNearestBaseDualCoreKV ρ hρ hρ1 p q D hp hq hD hpos hqpos hx hy hEq v lam hlam h0
  refine ⟨u,?_⟩
  apply hu.congr'
  apply Eventually.of_forall
  intro n
  change _=A n v.1
  unfold A
  rw [asepFiniteRangeActualFullEnergyDualResolventEq]

#print axioms asepFiniteRangeNearestBaseFullDualKV
end
end ASEPTwoPin
