import ASEPActualPalmCylinderTransitionLipschitz
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmSiteEventCylinder (x:Site) (b:Bool):
    ActualPalmCylinderSet {η:ActualPalmConfig|η x=b}:=by
  refine ⟨{x},fun η ξ h=>?_⟩
  change η x=b↔ξ x=b
  rw [h x (Finset.mem_singleton_self _)]

theorem actualPalmSiteEventBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (x:Site) (b:Bool):
    ∃C:ℝ,0≤C∧∀t:ℝ,∀ht:0≤t,t≤1→∀η:ActualPalmConfig,η x≠b→
      actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht η {ξ|ξ x=b}≤ENNReal.ofReal (C*t):=by
  let S:Set ActualPalmConfig:={η|η x=b}
  have hS:ActualPalmCylinderSet S:=actualPalmSiteEventCylinder x b
  let G:=actualPalmCylinderIndicator S hS
  have hG:G.1∈actualPalmCylinderSubmodule:=by
    refine ⟨{x},fun η ξ h=>?_⟩
    unfold G
    rw [actualPalmCylinderIndicatorApply,actualPalmCylinderIndicatorApply]
    have he:η∈S↔ξ∈S:=by
      change η x=b↔ξ x=b
      rw [h x (Finset.mem_singleton_self _)]
    rw [he]
  let F:actualPalmCylinderSubmodule:=⟨G.1,hG⟩
  obtain ⟨C,hC,H⟩:=actualPalmCylinderSupSmallTimeLipschitz ρ hρ hρ1 p hp hpos F
  refine ⟨C,hC,?_⟩
  intro t ht ht1 η hη
  have hz:G.1 η=0:=by unfold G;rw [actualPalmCylinderIndicatorApply];exact if_neg hη
  have hFG:(⟨F.1,actualPalmCylinderSubmodule.le_topologicalClosure F.2⟩:actualPalmCylinderSupClosure)=G:=rfl
  have HH:=H t ht ht1 η
  change ‖(actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht ⟨F.1,actualPalmCylinderSubmodule.le_topologicalClosure F.2⟩).1 η-G.1 η‖≤C*t at HH
  rw [hFG,hz,sub_zero] at HH
  rw [actualPalmTransitionMeasureCylinder ρ hρ hρ1 p hp t ht η S hS]
  apply ENNReal.ofReal_le_ofReal
  exact (Complex.re_le_norm _).trans HH

theorem actualPalmSiteFlipBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (x:Site):
    ∃C:ℝ,0≤C∧∀t:ℝ,∀ht:0≤t,t≤1→∀η:ActualPalmConfig,
      actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht η {ξ|ξ x≠η x}≤ENNReal.ofReal (C*t):=by
  obtain ⟨C0,hC0,H0⟩:=actualPalmSiteEventBound ρ hρ hρ1 p hp hpos x false
  obtain ⟨C1,hC1,H1⟩:=actualPalmSiteEventBound ρ hρ hρ1 p hp hpos x true
  refine ⟨max C0 C1,hC0.trans (le_max_left _ _),?_⟩
  intro t ht ht1 η
  cases H:η x
  · have he:{ξ:ActualPalmConfig|ξ x≠false}={ξ|ξ x=true}:=by ext ξ;simp [H]
    rw [he]
    exact (H1 t ht ht1 η (by simp [H])).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))
  · have he:{ξ:ActualPalmConfig|ξ x≠true}={ξ|ξ x=false}:=by ext ξ;simp [H]
    rw [he]
    exact (H0 t ht ht1 η (by simp [H])).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ht))

#print axioms actualPalmSiteEventCylinder
#print axioms actualPalmSiteEventBound
#print axioms actualPalmSiteFlipBound
end
end ASEPTwoPin
