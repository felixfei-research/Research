import ASEPActualPalmBallisticAbsorptionReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2500000

theorem actualPalmBallisticProjectedAZControl (lam T q α ρ B:ℝ) (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:0≤q) (hB:0≤B)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (m:ℕ) (δ:ℝ) (f:GlobalCloudL2×GlobalCloudL2) (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure)
    (hGap:f.1∈actualPalmFiniteFourierGapSubmodule m δ) (source:GlobalCloudL2)
    (hEq:∀g∈actualPalmFiniteFourierGapSubmodule m δ,(lam:ℂ)*inner ℂ g f.1-inner ℂ g f.2=inner ℂ g source)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g)) (r:ℕ→ℝ):
    let v:=actualPalmTaggedVelocity p
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let A:=∑'k:ℕ,actualDegreeBallisticA (k+1) (by omega) lam (r (k+1)) (u (k+1))
    let M:=500/min ((p 0+p 1)/8) ((p 2+p 3)/8)
    lam*‖f.1‖^2+actualPalmGraphEnergy f≤B^2 ∧
      E≠⊤∧E.toReal≤M*B^2∧A≠⊤∧A.toReal≤(1+M/4)*B^2:=by
  intro v u E A M
  have hfG:=actualPalmDegreeGraphClosedSubset ρ p m hf
  have hE0:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos f hfG
  have hMass:=actualPalmProjectedDualEnergyControl lam B hlam hB f source hE0 (hEq _ hGap) (hDual f hfG)
  have hE:=actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f hfG
  have hR:0<min ((p 0+p 1)/8) ((p 2+p 3)/8):=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  have hEfin:E≠⊤:=hE.1
  have hAfin:A≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT hq hα.le hρ hρ1 p hp hpos hx hy v f hfG r).1
  have hM0:0≤lam*‖f.1‖^2:=by positivity
  have hEtrue:actualPalmGraphEnergy f≤B^2:=by linarith
  have hEbound:E.toReal≤M*B^2:=by
    unfold M
    rw [div_mul_eq_mul_div,le_div_iff₀ hR]
    have hh:=hE.2
    change min ((p 0+p 1)/8) ((p 2+p 3)/8)*E.toReal≤500*actualPalmGraphEnergy f at hh
    nlinarith
  have hA: A≤ENNReal.ofReal lam*ENNReal.ofReal (‖f.1‖^2)+ENNReal.ofReal (1/4:ℝ)*E:=
    (actualPositiveMassAllDegreeAZBound lam T q α ρ hlam hT hq hα.le v f.1 r).1
  have hAr:=ENNReal.toReal_mono (by finiteness) hA
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hlam.le,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (by norm_num:0≤(1/4:ℝ))] at hAr
  exact ⟨hMass,hEfin,hEbound,hAfin,by nlinarith⟩

#print axioms actualPalmBallisticProjectedAZControl
end
end ASEPTwoPin
