import ASEPFiniteRangeMarkedJumpLindebergActualBound
import ASEPActualPalmMarkedCorrectedJumpLindeberg
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

theorem asepFiniteRangeMarkedCorrectedJumpLindeberg (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hM:asepFiniteRangeMarkedNaturalMartingaleProperty D (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) M)
    (hL:∀t,∃hG:MemLp (M t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (hRc:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (hLc:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[<] t) (𝓝 L))
    (ε η:ℝ) (he:0<ε) (hη:0<η):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let X:=fun t a=>asepFiniteRangeMarkedAxisRawMartingale D p k t a+M t a
    ∃T₀:NNReal,0<T₀∧∀T≥T₀,
      ∃H:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ≥0∞,Measurable H∧
        (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>X t a) T (ε*Real.sqrt T)≤H a)∧
        (∫⁻a,H a ∂μ)≤ENNReal.ofReal η:=by
  dsimp only
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let q:=fun n=>G (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))
  have hQ:Tendsto (fun n=>4*‖q n-u‖^2) atTop (𝓝 0):=by
    simpa using ((hU.sub (tendsto_const_nhds (x:=u))).norm.pow 2).const_mul 4
  obtain ⟨n,hn⟩:=(hQ.eventually (eventually_lt_nhds hη)).exists
  let K:ℝ:=(∑i:{z:Site // z∈D},|asepFiniteRangeMarkedAxisJumpWeight D k i|)+2*‖asepFiniteRangeMarkedEnvCylinder D ρ (V n) (g n)‖
  have hK:0≤K:=add_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) (by positivity)
  let b:=2*K/ε+1
  have hb:0<b:=by unfold b;positivity
  let T₀:NNReal:=⟨b^2,sq_nonneg _⟩
  have h0:0<T₀:=by exact_mod_cast (sq_pos_of_pos hb)
  refine ⟨T₀,h0,fun T hT=>?_⟩
  have hB:b≤Real.sqrt (T:ℝ):=by
    have H:=Real.sqrt_le_sqrt (show b^2≤(T:ℝ) by exact_mod_cast hT)
    rwa [Real.sqrt_sq hb.le] at H
  have hδ:2*K<ε*Real.sqrt (T:ℝ):=by
    have h:=mul_le_mul_of_nonneg_left hB he.le
    have hbE:ε*b=2*K+ε:=by unfold b;field_simp
    linarith
  obtain ⟨H,hHm,hHA,hHI⟩:=asepFiniteRangeMarkedCorrectedJumpLindebergActualBound D hD ρ hρ hρ1 p hp hpos k V g hg hR u hU M hM hL hRc hLc n T (h0.trans_le hT) _ hδ
  exact ⟨H,hHm,hHA,hHI.trans (ENNReal.ofReal_le_ofReal hn.le)⟩

#print axioms asepFiniteRangeMarkedCorrectedJumpLindeberg
end
end ASEPTwoPin
