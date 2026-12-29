import ASEPFiniteRangeGraphStrongCylinderApprox
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeGraphStrongUnitNegligible (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (Q:ℕ→GlobalCloudL2×GlobalCloudL2) (hQ:∀n,Q n∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (u:ASEPFiniteRangeArrowL2 D) (b:GlobalCloudL2)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos (Q n) (hQ n)) atTop (𝓝 u))
    (hL:Tendsto (fun n=>(Q n).2) atTop (𝓝 b))
    (ε:ℝ) (hε:0<ε):
    Tendsto (fun n:ℕ=>(asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      {a|∃j:ℕ,j<(n+1)^10∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧
        ε*actualPalmCorrectorGridScale n < |asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos (Q n) (hQ n) t a-
          asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos (Q n) (hQ n) j a| }) atTop (𝓝 0):=by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases htop:ζ=⊤
  · exact Eventually.of_forall fun _=>htop ▸ le_top
  have hζr:0<ζ.toReal:=ENNReal.toReal_pos hζ.ne' htop
  let δ:=ζ.toReal*ε^2/8
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨V,g,hg,hAp⟩:=asepFiniteRangeGraphStrongCylinderApprox D hD ρ hρ hρ1 p hp hpos Q hQ u b hU hL δ hδ
  let B:=‖actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g‖
  have hN:Tendsto (fun n:ℕ=>((n:ℝ)+1)) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hN':∀ᶠn:ℕ in atTop,4*B/ε≤(n:ℝ)+1:=(tendsto_atTop.mp hN) _
  filter_upwards [hAp,hN'] with n hAp hN
  let q:=Q n
  let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
  let N:ℕ:=(n+1)^10
  let S:=actualPalmCorrectorGridScale n
  have hS:0<S:=by unfold S actualPalmCorrectorGridScale;positivity
  have hS1:(n:ℝ)+1≤S:=by
    unfold S actualPalmCorrectorGridScale
    exact le_self_pow₀ (by linarith [show 0≤(n:ℝ) by positivity]) (by decide)
  have hB:2*B≤ε*S/2:=by
    have H:4*B≤ε*((n:ℝ)+1):=by have h:4*B≤((n:ℝ)+1)*ε:=(div_le_iff₀ hε).mp hN;linarith
    linarith [mul_le_mul_of_nonneg_left hS1 hε.le]
  let X:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos (Q n) (hQ n)
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have hIncl:{a|∃j:ℕ,j<N∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧ε*S < |X t a-X j a| }⊆
    {a|∃j:ℕ,j<N∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧ε*S/2+2*B < |X t a-X j a| }:=by
    rintro a ⟨j,hj,t,hjt,htj,h⟩
    exact ⟨j,hj,t,hjt,htj,(show ε*S/2+2*B≤ε*S by linarith).trans_lt h⟩
  change μ {a|∃j:ℕ,j<N∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧ε*S < |X t a-X j a| }≤ζ
  apply (measure_mono hIncl).trans
  apply (asepFiniteRangeCloudGraphEndpointUnitMaximal D hD ρ hρ hρ1 p hp hpos q (hQ n) V g hg N (ε*S/2) (by positivity)).trans
  rw [←ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  have hNS:(N:ℝ)=S^2:=by unfold N S actualPalmCorrectorGridScale;push_cast;rw [←pow_mul]
  change (N:ℝ)*(32*actualPalmGraphEnergy (q-r)+4*‖q.2-r.2‖^2)/(ε*S/2)^2≤ζ.toReal
  rw [hNS]
  apply (div_le_iff₀ (sq_pos_of_pos (by positivity))).mpr
  have H:S^2*(32*actualPalmGraphEnergy (q-r)+4*‖q.2-r.2‖^2)≤S^2*δ:=mul_le_mul_of_nonneg_left hAp (sq_nonneg _)
  unfold δ at H
  nlinarith [mul_nonneg hζr.le (sq_nonneg (ε*S))]

#print axioms asepFiniteRangeGraphStrongUnitNegligible
end
end ASEPTwoPin
