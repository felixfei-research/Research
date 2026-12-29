import ASEPActualPalmStripCycleCoefficientExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualStripCycleTrueGraphSector (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (u g:GlobalCloudL2×GlobalCloudL2) (hu:u∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖actualStripCyclePair ρ hρ.le hρ1.le u.1 g.1‖≤
      (324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4)*
      (500/min ((p 0+p 1)/8) ((p 2+p 3)/8))*
      Real.sqrt (-(inner ℂ u.1 u.2).re)*Real.sqrt (-(inner ℂ g.1 g.2).re):=by
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  obtain ⟨hU,hU'⟩:=actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy u hu
  obtain ⟨hG,hG'⟩:=actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy g hg
  change actualGlobalReferenceExchangeEnergy u.1≠⊤ at hU
  change actualGlobalReferenceExchangeEnergy g.1≠⊤ at hG
  change r*(actualGlobalReferenceExchangeEnergy u.1).toReal≤500*(-(inner ℂ u.1 u.2).re) at hU'
  change r*(actualGlobalReferenceExchangeEnergy g.1).toReal≤500*(-(inner ℂ g.1 g.2).re) at hG'
  have h1:(actualGlobalReferenceExchangeEnergy u.1).toReal≤(500/r)*(-(inner ℂ u.1 u.2).re):=by
    rw [div_mul_eq_mul_div];exact (le_div_iff₀ hr).mpr (by linarith only [hU'])
  have h2:(actualGlobalReferenceExchangeEnergy g.1).toReal≤(500/r)*(-(inner ℂ g.1 g.2).re):=by
    rw [div_mul_eq_mul_div];exact (le_div_iff₀ hr).mpr (by linarith only [hG'])
  let K:ℝ:=324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4
  have hK:0≤K:=by unfold K;positivity
  have H:‖actualStripCyclePair ρ hρ.le hρ1.le u.1 g.1‖≤K*Real.sqrt (actualGlobalReferenceExchangeEnergy u.1).toReal*
    Real.sqrt (actualGlobalReferenceExchangeEnergy g.1).toReal:=(actualStripCyclePairSector ρ hρ.le hρ1.le u.1 g.1 hU hG).2
  apply H.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hK) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity)).trans_eq
  have hC:0≤(500/r:ℝ):=by positivity
  rw [Real.sqrt_mul hC,Real.sqrt_mul hC]
  change _=K*(500/r)*Real.sqrt (-(inner ℂ u.1 u.2).re)*Real.sqrt (-(inner ℂ g.1 g.2).re)
  calc
    _=K*(Real.sqrt (500/r))^2*Real.sqrt (-(inner ℂ u.1 u.2).re)*Real.sqrt (-(inner ℂ g.1 g.2).re):=by ring
    _=_:=by rw [Real.sq_sqrt hC]

#print axioms actualStripCycleTrueGraphSector
end
end ASEPTwoPin
