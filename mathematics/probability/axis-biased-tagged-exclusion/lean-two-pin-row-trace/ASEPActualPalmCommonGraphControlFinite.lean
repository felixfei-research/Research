import ASEPActualPalmUniformMixedCutoffDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCommonGraphControlFinite (T q α ρ c γ C:ℝ)
    (hT:1≤T) (hq:0≤q) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (a:(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction a.1.1 n
    let r:=fun n=>√(C*actualVacancyCutoffDelta γ c (n+1))
    (∑'n,complexExchangeEnergy n (u n))≠⊤∧
      (∑'k:ℕ,actualCommonLowParentWeight (k+1)*actualCommonLowRadiusMass (k+1) (by omega) (r (k+1)) ρ v (u (k+1)) (actualReferenceVecL2 (u (k+1))))≠⊤∧
      ∀k,actualDegreeDriftLogMass (k+1) ρ v (u (k+1))≠⊤:=by
  intro u r
  have hE:(∑'n,complexExchangeEnergy n (u n))≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a.1 a.2).1
  have hAZ:=actualPalmClosedGraphPositiveMassAZFinite 1 T q α ρ (by norm_num) hT hq hα.le hρ hρ1 p hp hpos hx hy v a.1 a.2 r
  have hM:=actualCommonLowGraphSummability 1 T q α ρ (c/2) γ (√C) (by norm_num) hT hα hα1 (by positivity) hγ (Real.sqrt_pos.mpr hC) v u r
    (fun n=>Real.sqrt_nonneg _) (fun n=>actualCommonPinSqrtRadiusBound γ c C hγ hc hC n) hAZ.1 hAZ.2
  refine ⟨hE,hM,fun k=>?_⟩
  let n:=k+1
  let t:=T*((n:ℝ)+1)
  have ht:1≤t:=by unfold t;apply one_le_mul_of_one_le_of_one_le hT;linarith [show 0≤(n:ℝ) by positivity]
  have h:=actualDegreeBallisticWeighted n (by omega) 1 T q α ρ c γ (by norm_num) hT hα hα1 hc hγ1 v (u n)
  have hEn:complexExchangeEnergy n (u n)≠⊤:=ne_top_of_le_ne_top hE (ENNReal.le_tsum n)
  have hA:actualDegreeBallisticA n (by omega) 1 (ballisticDegreeRadius c γ n) (u n)≠⊤:=ne_top_of_le_ne_top (by finiteness)
    (actualBallisticDegreeAFullBound n (by omega) 1 _ (by norm_num) (u n) (actualCloudDegreeLpHomogeneous _ _))
  have hZ:=actualBallisticDegreeZFinite n (by omega) 1 t (((n:ℝ)+1)^(-q)) α ρ (ballisticDegreeRadius c γ n) (by norm_num) ht hα.le v (u n) (actualCloudDegreeLpHomogeneous _ _)
  have hW:ENNReal.ofReal (((n:ℝ)+1)⁻¹^3)≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hfin:ENNReal.ofReal (((n:ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass n ρ v (u n)≠⊤:=ne_top_of_le_ne_top (by finiteness) h
  intro he;rw [he,ENNReal.mul_top hW] at hfin;exact hfin rfl

#print axioms actualPalmCommonGraphControlFinite
end
end ASEPTwoPin
