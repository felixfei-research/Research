import ASEPFiniteRangeRealGraphCylinderGenerator
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeRealGraphPairCylinder (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈asepFiniteRangeCylinderGraph ρ D p):
    actualPalmRealGraphPair q∈asepFiniteRangeCylinderGraph ρ D p:=by
  obtain ⟨V,g,hg,he⟩:=asepFiniteRangeCylinderGraphExactPair ρ hρ hρ1 D hD p hp hpos q hq
  rw [he]
  unfold actualPalmRealGraphPair
  dsimp only
  rw [actualPalmRealLpCylinder V g hg,asepFiniteRangeRealLpCylinderGenerator D ρ hρ hρ1 p V g hg]
  exact Submodule.subset_span ⟨V,actualPalmRealCoeffMap∘g,actualPalmCylinderRealCoeffSupport V g hg,rfl⟩

theorem asepFiniteRangeRealGraphPairClosed (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    actualPalmRealGraphPair q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=by
  change actualPalmRealGraphPair q∈closure (asepFiniteRangeCylinderGraph ρ D p:Set _)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hd⟩:=Metric.mem_closure_iff.mp (show q∈closure (asepFiniteRangeCylinderGraph ρ D p:Set _) from hq) ε hε
  refine ⟨actualPalmRealGraphPair r,asepFiniteRangeRealGraphPairCylinder D hD ρ hρ hρ1 p hp hpos r hr,?_⟩
  have H:dist (actualPalmRealGraphPair q) (actualPalmRealGraphPair r)≤dist q r:=by simpa using (actualPalmRealGraphPairLipschitz.dist_le_mul q r)
  exact H.trans_lt hd

theorem asepFiniteRangeRealGraphCylinderApproximation (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0),
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>(actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)))
        atTop (𝓝 (actualPalmRealGraphPair q)):=by
  have hcl:q∈closure (asepFiniteRangeCylinderGraph ρ D p:Set _):=hq
  have hA:∀n:ℕ,∃r∈asepFiniteRangeCylinderGraph ρ D p,dist q r<((n:ℝ)+1)⁻¹:=fun n=>Metric.mem_closure_iff.mp hcl _ (inv_pos.mpr (by positivity))
  choose r hr hd using hA
  have hB:∀n:ℕ,∃(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),r n=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg):=fun n=>asepFiniteRangeCylinderGraphExactPair ρ hρ hρ1 D hD p hp hpos (r n) (hr n)
  choose V g hg he using hB
  refine ⟨V,(fun n=>actualPalmRealCoeffMap∘g n),fun n=>actualPalmCylinderRealCoeffSupport (V n) (g n) (hg n),?_,?_⟩
  · intro n η
    rw [actualPalmCylinderRealCoeffEval]
    rfl
  · have hR:Tendsto r atTop (𝓝 q):=by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have H:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      obtain ⟨N,HN⟩:=eventually_atTop.mp (H.eventually (eventually_lt_nhds hε))
      refine ⟨N,fun n hn=>?_⟩
      rw [dist_comm]
      exact (hd n).trans (HN n hn)
    have H:=actualPalmRealGraphPairLipschitz.continuous.continuousAt.tendsto.comp hR
    apply H.congr'
    filter_upwards [] with n
    change actualPalmRealGraphPair (r n)=_
    rw [he n]
    unfold actualPalmRealGraphPair
    dsimp only
    rw [actualPalmRealLpCylinder (V n) (g n) (hg n),asepFiniteRangeRealLpCylinderGenerator D ρ hρ hρ1 p (V n) (g n) (hg n)]

#print axioms asepFiniteRangeRealGraphPairCylinder
#print axioms asepFiniteRangeRealGraphPairClosed
#print axioms asepFiniteRangeRealGraphCylinderApproximation
end
end ASEPTwoPin
