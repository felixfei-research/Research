import ASEPActualPalmArrowGradientClosedGraphExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def actualPalmCorrectorArrowGradient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):ActualPalmArrowL2:=
  actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
    (actualPalmTaggedCorrectorCloudAllMass lam ρ p k,actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k)
    (actualPalmTaggedCorrectorGraphPair ρ hρ hρ1 p hp hpos lam k)

theorem actualPalmCorrectorArrowGradientCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Cauchy (Filter.map (fun lam:ℝ=>actualPalmCorrectorArrowGradient ρ hρ hρ1 p hp hpos lam k)
      (nhdsWithin 0 (Ioi 0))):=by
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  haveI:NeBot L:=by unfold L;infer_instance
  let A:=fun lam:ℝ=>(actualPalmTaggedCorrectorCloudAllMass lam ρ p k,actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k)
  let G:=fun lam:ℝ=>actualPalmCorrectorArrowGradient ρ hρ hρ1 p hp hpos lam k
  have hG (lam:ℝ):A lam∈(actualPalmCylinderGraph ρ p).topologicalClosure:=actualPalmTaggedCorrectorGraphPair ρ hρ hρ1 p hp hpos lam k
  have hlim:=actualPalmTaggedCorrectorTrueEnergyCauchy ρ hρ hρ1 p hp hpos k hv
  change Tendsto (fun lm:ℝ×ℝ=>ENNReal.ofReal (actualPalmGraphEnergy (A lm.1-A lm.2)))
    (Filter.comap Prod.fst L ⊓ Filter.comap Prod.snd L) (𝓝 0) at hlim
  change Cauchy (Filter.map G L)
  apply actualCauchyFromJointDistance
  intro ε hε
  have hε2:0<ENNReal.ofReal (ε^2/2):=ENNReal.ofReal_pos.mpr (by positivity)
  have hEv:∀ᶠlm:ℝ×ℝ in L×ˢL,ENNReal.ofReal (actualPalmGraphEnergy (A lm.1-A lm.2))<ENNReal.ofReal (ε^2/2):=
    hlim (Iio_mem_nhds hε2)
  filter_upwards [hEv] with lm hh
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  unfold G actualPalmCorrectorArrowGradient
  rw [←actualPalmArrowGradientGraphSub]
  rw [actualPalmArrowGradientClosedGraphExact]
  have hh':actualPalmGraphEnergy (A lm.1-A lm.2)<ε^2/2:=(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hh
  linarith

theorem actualPalmCorrectorArrowGradientLimitExists (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃G:ActualPalmArrowL2,Tendsto (fun lam:ℝ=>actualPalmCorrectorArrowGradient ρ hρ hρ1 p hp hpos lam k)
      (nhdsWithin 0 (Ioi 0)) (𝓝 G):=
  CompleteSpace.complete (actualPalmCorrectorArrowGradientCauchy ρ hρ hρ1 p hp hpos k hv)

def actualPalmCorrectorArrowGradientLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):ActualPalmArrowL2:=
  (actualPalmCorrectorArrowGradientLimitExists ρ hρ hρ1 p hp hpos k hv).choose

theorem actualPalmCorrectorArrowGradientStrongLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun lam:ℝ=>actualPalmCorrectorArrowGradient ρ hρ hρ1 p hp hpos lam k)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (actualPalmCorrectorArrowGradientLimit ρ hρ hρ1 p hp hpos k hv)):=
  (actualPalmCorrectorArrowGradientLimitExists ρ hρ hρ1 p hp hpos k hv).choose_spec

#print axioms actualPalmCorrectorArrowGradientCauchy
#print axioms actualPalmCorrectorArrowGradientLimitExists
#print axioms actualPalmCorrectorArrowGradientStrongLimit
end
end ASEPTwoPin
