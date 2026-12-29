import ASEPActualPalmRealTimeTransitionPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmCylinderSupSmallTimeLipschitz (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (F:actualPalmCylinderSubmodule):
    ∃C:ℝ,0≤C∧∀t:ℝ,∀ht:0≤t,t≤1→∀η:ActualPalmConfig,
      ‖(actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht ⟨F.1,actualPalmCylinderSubmodule.le_topologicalClosure F.2⟩).1 η-F.1 η‖≤C*t:=by
  obtain ⟨V,g,hG,hF⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
  let s:=Real.sqrt (ρ*(1-ρ))
  let V1:=actualPalmCylinderSupport V
  let g1:=actualPalmCylinderGenerator ρ p V g
  let V2:=actualPalmCylinderSupport V1
  let g2:=actualPalmCylinderGenerator ρ p V1 g1
  let B1:=actualPalmCylinderUniformBound ρ s V1 g1
  let B2:=actualPalmCylinderUniformBound ρ s V2 g2
  have hB1:0≤B1:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  have hB2:0≤B2:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  refine ⟨B1+B2/2,by positivity,?_⟩
  intro t ht ht1 η
  let G:actualPalmCylinderSupClosure:=⟨F.1,actualPalmCylinderSubmodule.le_topologicalClosure F.2⟩
  have H:=actualPalmInfiniteSupFirstJump ρ hρ hρ1 p hp hpos G V g hG hF t ht η
  dsimp only at H
  let A:=actualPalmPhysicalCylinderGenerator ρ s p V g η
  have hA:‖A‖≤B1:=by
    unfold A B1 V1 g1
    rw [←actualPalmCylinderGeneratorEval ρ hρ hρ1 p V g hG η]
    exact actualPalmCylinderUniformBoundEval ρ s _ _ η
  let z:ℂ:=(actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht G).1 η-F.1 η
  have hr:‖z-(t:ℂ)*A‖≤B2*t^2/2:=H
  have hprod:‖(t:ℂ)*A‖≤t*B1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hA ht
  have hz:‖z‖≤‖z-(t:ℂ)*A‖+‖(t:ℂ)*A‖:=by
    rw [←sub_add_cancel z ((t:ℂ)*A)] at ⊢
    simpa only [sub_add_cancel] using norm_add_le (z-(t:ℂ)*A) ((t:ℂ)*A)
  change ‖z‖≤_
  have ht2:t^2≤t:=by nlinarith
  have h2:=mul_le_mul_of_nonneg_left ht2 hB2
  linarith

#print axioms actualPalmCylinderSupSmallTimeLipschitz
end
end ASEPTwoPin
