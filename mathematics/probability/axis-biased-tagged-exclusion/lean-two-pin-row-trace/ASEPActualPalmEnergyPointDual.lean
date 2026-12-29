import ASEPActualPalmZeroMassEnergyCriterion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmHigherDegreePointEnergy (g:GlobalCloudL2) (A:Finset Site) (hA:2≤A.card):
    ENNReal.ofReal (‖g A‖^2)≤12*((A.card-1:ℕ):ℝ≥0∞)*complexExchangeEnergy A.card g:=by
  obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1<A.card)
  let u:=actualCloudDegreeLpRestriction g A.card
  have hu:∀B:Finset Site,B.card≠A.card→u B=0:=by
    intro B hB
    change actualCloudDegreeRestriction g A.card B=0
    simp [actualCloudDegreeRestriction,hB]
  have htrace:=actualComplexTwoPinL2 A.card u hu (actualReferenceVecL2 u) a b hab
  have hpoint:ENNReal.ofReal (‖g A‖^2)≤complexPinMass A.card u a b:=by
    unfold complexPinMass
    have h:=ENNReal.le_tsum (f:=fun B:Finset Site=>if B.card=A.card∧a∈B∧b∈B then ENNReal.ofReal (‖u B‖^2) else 0) A
    have hh:u A=g A:=by change actualCloudDegreeRestriction g A.card A=g A;simp [actualCloudDegreeRestriction]
    simpa only [hh,ha,hb,true_and,eq_self,if_true] using h
  exact hpoint.trans (by simpa [u,actualCloudDegreeLpRestrictionEnergy] using htrace)

theorem actualPalmHigherDegreePointGraphEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (A:Finset Site) (hA:2≤A.card):
    ‖a.1 A‖≤Real.sqrt (6000*((A.card-1:ℕ):ℝ)/min ((p 0+p 1)/8) ((p 2+p 3)/8))*Real.sqrt (actualPalmGraphEnergy a):=by
  let E:=∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeLpRestriction a.1 n)
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  have hE:=actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha
  have hEf:E≠⊤:=hE.1
  have hEr:r*E.toReal≤500*actualPalmGraphEnergy a:=hE.2
  have hEn:complexExchangeEnergy A.card a.1≤E:=by
    unfold E
    rw [←actualCloudDegreeLpRestrictionEnergy a.1 A.card]
    exact ENNReal.le_tsum A.card
  have hpoint:ENNReal.ofReal (‖a.1 A‖^2)≤12*((A.card-1:ℕ):ℝ≥0∞)*E:=
    (actualPalmHigherDegreePointEnergy a.1 A hA).trans (mul_le_mul_left' hEn _)
  have hh:=ENNReal.toReal_mono (by finiteness) hpoint
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_natCast] at hh
  have hD:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos a ha
  have hR:0≤6000*((A.card-1:ℕ):ℝ)/r:=by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hR,Real.sq_sqrt hD,div_mul_eq_mul_div,le_div_iff₀ hr]
  have h1:=mul_le_mul_of_nonneg_left hEr (by positivity:0≤12*((A.card-1:ℕ):ℝ))
  have h2:=mul_le_mul_of_nonneg_right hh hr.le
  nlinarith

#print axioms actualPalmHigherDegreePointEnergy
#print axioms actualPalmHigherDegreePointGraphEnergy
end
end ASEPTwoPin
