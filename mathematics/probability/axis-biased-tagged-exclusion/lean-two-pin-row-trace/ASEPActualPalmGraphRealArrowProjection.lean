import ASEPActualPalmGraphRealProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmRealGraphArrow (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (actualPalmRealGraphPair q) (actualPalmRealGraphPairClosed ρ hρ hρ1 p hp hpos q hq)=
      actualPalmRealLp (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos q hq):=by
  apply lp.ext;funext e
  exact actualPalmRealCoeffMapArrow ρ p q.1 e

theorem actualPalmRealGraphEnergyLE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    actualPalmGraphEnergy (actualPalmRealGraphPair q)≤actualPalmGraphEnergy q:=by
  have h1:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos (actualPalmRealGraphPair q) (actualPalmRealGraphPairClosed ρ hρ hρ1 p hp hpos q hq)
  have h2:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos q hq
  rw [actualPalmRealGraphArrow ρ hρ hρ1 p hp hpos q hq] at h1
  have h3:‖actualPalmRealLp (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos q hq)‖^2≤
       ‖actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos q hq‖^2:=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (actualPalmRealLpNormLE _)
  linarith

theorem actualPalmRealGraphPairSub (q r:GlobalCloudL2×GlobalCloudL2):
    actualPalmRealGraphPair (q-r)=actualPalmRealGraphPair q-actualPalmRealGraphPair r:=by
  unfold actualPalmRealGraphPair
  simp only [Prod.fst_sub,Prod.snd_sub,actualPalmRealLpSub,Prod.mk_sub_mk]

theorem actualPalmRealGraphCylinderApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0),
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>(actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)))
        atTop (𝓝 (actualPalmRealGraphPair q)):=by
  have hcl:q∈closure (actualPalmCylinderGraph ρ p:Set _):=hq
  have hA:∀n:ℕ,∃r∈actualPalmCylinderGraph ρ p,dist q r<((n:ℝ)+1)⁻¹:=fun n=>Metric.mem_closure_iff.mp hcl _ (inv_pos.mpr (by positivity))
  choose r hr hd using hA
  have hB:∀n:ℕ,∃(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),r n=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg):=fun n=>actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos (r n) (hr n)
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
    rw [actualPalmRealLpCylinder (V n) (g n) (hg n),actualPalmRealLpCylinderGenerator ρ hρ hρ1 p (V n) (g n) (hg n)]

#print axioms actualPalmRealGraphArrow
#print axioms actualPalmRealGraphEnergyLE
#print axioms actualPalmRealGraphPairSub
#print axioms actualPalmRealGraphCylinderApproximation
end
end ASEPTwoPin
