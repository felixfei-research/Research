import ASEPFiniteRangeMarkedCorrectedGaussianCharacteristic
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepNatShiftedLimit {E:Type*} [TopologicalSpace E] (f:ℕ→E) (L:E) (b:ℕ)
    (h:Tendsto (fun n=>f (n+b)) atTop (𝓝 L)):Tendsto f atTop (𝓝 L):=by
  have hsub:Tendsto (fun n:ℕ=>n-b) atTop atTop:=by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m+b)] with n hn
    omega
  apply (h.comp hsub).congr'
  filter_upwards [eventually_ge_atTop b] with n hn
  change f (n-b+b)=f n
  rw [Nat.sub_add_cancel hn]

theorem asepFiniteRangeMarkedCorrectedGaussianCharacteristicSquare (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
    let c:=‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2
    Tendsto (fun n:ℕ=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(M ((n^2:ℕ):NNReal) a-M 0 a)) ∂μ)
      atTop (𝓝 (Real.exp (-(c/2)):ℂ)):=by
  dsimp only
  obtain ⟨b,hb,H⟩:=asepFiniteRangeMarkedCorrectedGaussianCharacteristic D hD ρ hρ hρ1 p hp hpos k V g hg hR
  exact asepNatShiftedLimit _ _ b H

#print axioms asepNatShiftedLimit
#print axioms asepFiniteRangeMarkedCorrectedGaussianCharacteristicSquare
end
end ASEPTwoPin
