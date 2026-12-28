import ASEPActualPalmCutoffUniformFirstJump
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCutoffLimitFirstJump (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (S:ℕ→Fin 4→Finset Site)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hevent:∀ᶠn in atTop,0<actualPalmFiniteArrowRate p (S n) ∧
      (∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆S n i) ∧
      (∀i,actualPalmBulkAffectedSites (actualPalmCylinderSupport V) (actualPalmDirection (actualNearestTagKind i))⊆S n i))
    (P:ℝ→(Site→Bool)→ℂ)
    (hlim:∀t≥0,∀η, Tendsto (fun n=>actualPalmFiniteArrowPoisson p (S n) (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) t η)
       atTop (𝓝 (P t η))):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let V1:=actualPalmCylinderSupport V
    let g1:=actualPalmCylinderGenerator ρ p V g
    let V2:=actualPalmCylinderSupport V1
    let g2:=actualPalmCylinderGenerator ρ p V1 g1
    (∀η,P 0 η=F η) ∧
    (∀t≥0,∀η,‖P t η-F η-(t:ℂ)*actualPalmPhysicalCylinderGenerator ρ s p V g η‖≤
      actualPalmCylinderUniformBound ρ s V2 g2*t^2/2) ∧
    (∀η,HasDerivWithinAt (fun t=>P t η) (actualPalmPhysicalCylinderGenerator ρ s p V g η) (Set.Ici 0) 0):=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let V1:=actualPalmCylinderSupport V
  let g1:=actualPalmCylinderGenerator ρ p V g
  let V2:=actualPalmCylinderSupport V1
  let g2:=actualPalmCylinderGenerator ρ p V1 g1
  let M:=actualPalmCylinderUniformBound ρ s V2 g2
  have h0:∀η,P 0 η=F η:=by
    intro η
    apply tendsto_nhds_unique (hlim 0 le_rfl η)
    have H:Tendsto (fun _:ℕ=>F η) atTop (𝓝 (F η)):=tendsto_const_nhds
    exact H.congr' (Eventually.of_forall (fun n=>(actualPalmFiniteArrowPoissonAtZero p (S n) F η).symm))
  have hquad:∀t≥0,∀η,‖P t η-F η-(t:ℂ)*actualPalmPhysicalCylinderGenerator ρ s p V g η‖≤M*t^2/2:=by
    intro t ht η
    have hl:=
      (((hlim t ht η).sub (tendsto_const_nhds (x:=F η))).sub (tendsto_const_nhds (x:=(t:ℂ)*actualPalmPhysicalCylinderGenerator ρ s p V g η))).norm
    apply le_of_tendsto hl
    filter_upwards [hevent] with n hn
    exact actualPalmCutoffUniformFirstJump ρ hρ hρ1 p hp (S n) hn.1 V g hG hn.2.1 hn.2.2 t ht η
  refine ⟨h0,hquad,?_⟩
  intro η
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ s V2 g2 η)
  apply actualPalmQuadraticFirstJumpDerivative _ _ (M/2) (by positivity)
  intro t ht
  rw [h0]
  exact (hquad t ht η).trans_eq (by ring)

#print axioms actualPalmCutoffLimitFirstJump
end
end ASEPTwoPin
