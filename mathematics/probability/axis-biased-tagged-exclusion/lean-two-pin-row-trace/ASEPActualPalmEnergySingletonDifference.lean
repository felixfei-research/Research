import ASEPActualPalmEnergyPointDual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmSingletonNeighborEnergy (g:GlobalCloudL2) (a b:Site) (hab:neighbor a b):
    ENNReal.ofReal (‖g {a}-g {b}‖^2)≤complexExchangeEnergy 1 g:=by
  unfold complexExchangeEnergy
  have h:=ENNReal.le_tsum (f:=fun e:(Site×Site)×Finset Site=>
    if neighbor e.1.1 e.1.2∧e.2.card=1 then ENNReal.ofReal (‖g e.2-g (swapSet e.1.1 e.1.2 e.2)‖^2) else 0) ((a,b),{a})
  simpa [hab,swapSet] using h

theorem actualPalmSingletonPathEnergy (a b:Site):
    ∃ C:ℝ,0≤C∧∀g:GlobalCloudL2,‖g {a}-g {b}‖≤C*Real.sqrt ((complexExchangeEnergy 1 g).toReal):=by
  have h:=actualLatticeNeighborConnected a b
  induction h with
  | refl=>exact ⟨0,le_rfl,fun g=>by simp⟩
  | @tail b c hab hbc ih=>
    obtain ⟨C,hC,hB⟩:=ih
    refine ⟨C+1,by positivity,fun g=>?_⟩
    have hE:complexExchangeEnergy 1 g≠⊤:=actualPalmReferenceEnergyFinite 1 g
    have h:=ENNReal.toReal_mono hE (actualPalmSingletonNeighborEnergy g b c hbc)
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
    have hbc':‖g {b}-g {c}‖≤Real.sqrt ((complexExchangeEnergy 1 g).toReal):=by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rwa [Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [show g {a}-g {c}=(g {a}-g {b})+(g {b}-g {c}) by ring]
    exact ((norm_add_le _ _).trans (add_le_add (hB g) hbc')).trans_eq (by ring)

theorem actualPalmSingletonPathGraphEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (x y:Site):∃ C:ℝ,0≤C∧∀ a:GlobalCloudL2×GlobalCloudL2, a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖a.1 {x}-a.1 {y}‖≤C*Real.sqrt (actualPalmGraphEnergy a):=by
  obtain ⟨C,hC,h⟩:=actualPalmSingletonPathEnergy x y
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  refine ⟨C*Real.sqrt (500/r),by positivity,fun a ha=>?_⟩
  let E:=∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeLpRestriction a.1 n)
  have hE:=actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha
  have hEf:E≠⊤:=hE.1
  have hEr:r*E.toReal≤500*actualPalmGraphEnergy a:=hE.2
  have hEn:complexExchangeEnergy 1 a.1≤E:=by
    unfold E
    rw [←actualCloudDegreeLpRestrictionEnergy a.1 1]
    exact ENNReal.le_tsum 1
  have he:=ENNReal.toReal_mono hEf hEn
  have hD:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos a ha
  have hEnr:E.toReal≤500/r*actualPalmGraphEnergy a:=by rw [div_mul_eq_mul_div,le_div_iff₀ hr];linarith
  have hb:=Real.sqrt_le_sqrt (he.trans hEnr)
  rw [Real.sqrt_mul (by positivity:0≤500/r)] at hb
  exact (h a.1).trans ((mul_le_mul_of_nonneg_left hb hC).trans_eq (by ring))

#print axioms actualPalmSingletonNeighborEnergy
#print axioms actualPalmSingletonPathEnergy
#print axioms actualPalmSingletonPathGraphEnergy
end
end ASEPTwoPin
