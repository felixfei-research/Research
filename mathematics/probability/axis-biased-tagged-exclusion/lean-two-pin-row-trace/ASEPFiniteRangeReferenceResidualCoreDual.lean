import ASEPFiniteRangeCoreDualSymmetricGraphBound
import ASEPActualPalmPhysicalResidualLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeNearestUnitCoreDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p t:Site→ℝ)
    (hp:∀i,0≤p i) (ht:∀i,0≤t i) (hpos:0<∑i∈D,p i) (htpos:0<∑i∈D,t i)
    (q:Fin 4→ℝ) (hq:∀i,0≤q i) (hqpos:0<∑i:Fin 4,q i)
    (hEq:(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure≤(actualPalmCylinderGraph ρ q).topologicalClosure)
    (K:ℝ) (hK:0≤K)
    (hcomp:∀g:asepFiniteRangeCommonCylinderCore,‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g‖≤
      K*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (f:GlobalCloudL2) (C:ℝ) (hC:0<C)
    (hf:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ q).topologicalClosure→
      actualPalmGraphEnergy a≤1→‖inner ℂ a.1 f‖<C)
    (g:asepFiniteRangeCommonCylinderCore):
    ‖inner ℂ f g.1‖≤C*K*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=by
  let a:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD t ht htpos g
  have he:a.1.1=g.1:=asepFiniteRangeCommonCylinderGraphLiftFirst ρ hρ hρ1 D hD t ht htpos g
  have hE:0≤actualPalmGraphEnergy a.1:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD t ht htpos _ a.2)
  have H:=actualPalmGraphUnitDualSquared ρ q f C hC hf a.1 (hEq a.2) hE
  rw [he,norm_inner_symm] at H
  have hG:=asepFiniteRangeCommonCylinderGradientEnergy ρ hρ hρ1 D hD t ht htpos g
  change ‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g‖^2=2*actualPalmGraphEnergy a.1 at hG
  have hN:‖inner ℂ f g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,hG]
    nlinarith [mul_nonneg (sq_nonneg C) hE]
  apply hN.trans
  calc
    _≤C*(K*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖):=mul_le_mul_of_nonneg_left (hcomp g) hC.le
    _=_:=by ring

theorem asepFiniteRangeReferenceResidualCoreDualLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p t:Site→ℝ)
    (hp:∀i,0≤p i) (ht:∀i,0≤t i) (hpos:0<∑i∈D,p i) (htpos:0<∑i∈D,t i)
    (q:Fin 4→ℝ) (hq:∀i,0≤q i) (hqpos:0<∑i:Fin 4,q i) (hx:0<q 0+q 1) (hy:0<q 2+q 3)
    (hEq:(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure≤(actualPalmCylinderGraph ρ q).topologicalClosure)
    (K:ℝ) (hK:0≤K)
    (hcomp:∀g:asepFiniteRangeCommonCylinderCore,‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g‖≤
      K*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q i≠0):
    let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 q hq hqpos k hv
    (∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ b g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)∧
    ∀ε:ℝ,0<ε→∀ᶠlam:ℝ in nhdsWithin 0 (Ioi 0),∀g:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ (actualPalmTaggedCorrectorResidual ρ hρ hρ1 q hq hqpos lam k-b) g.1‖≤
        ε*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=by
  intro b
  constructor
  · obtain ⟨C,hC,H⟩:=actualPalmResidualLimitTrueAbsolute ρ hρ hρ1 q hq hqpos hx hy k hv
    exact ⟨C*K,by positivity,fun g=>asepFiniteRangeNearestUnitCoreDual ρ hρ hρ1 D hD p t hp ht hpos htpos q hq hqpos hEq K hK hcomp b C hC H g⟩
  · intro ε hε
    let δ:=ε/(K+1)
    have hδ:0<δ:=by unfold δ; positivity
    filter_upwards [actualPalmTaggedResidualLimitTrueUnit ρ hρ hρ1 q hq hqpos hx hy k hv δ hδ] with lam H
    intro g
    apply (asepFiniteRangeNearestUnitCoreDual ρ hρ hρ1 D hD p t hp ht hpos htpos q hq hqpos hEq K hK hcomp _ δ hδ H g).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hK':0<K+1:=by linarith
    unfold δ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hK').mpr
    nlinarith

#print axioms asepFiniteRangeNearestUnitCoreDual
#print axioms asepFiniteRangeReferenceResidualCoreDualLimit
end
end ASEPTwoPin
