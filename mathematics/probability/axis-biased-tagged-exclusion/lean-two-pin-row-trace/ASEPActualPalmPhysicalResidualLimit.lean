import ASEPActualPalmPhysicalResidualL2Cauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmTaggedFullPhysicalResidualLimitExists (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃b:GlobalCloudL2,Tendsto (fun lam:ℝ=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k)
      (nhdsWithin 0 (Ioi 0)) (𝓝 b):=
  CompleteSpace.complete (actualPalmTaggedFullPhysicalResidualL2Cauchy ρ hρ hρ1 p hp hpos k hv)

def actualPalmTaggedResidualLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):GlobalCloudL2:=
  (actualPalmTaggedFullPhysicalResidualLimitExists ρ hρ hρ1 p hp hpos k hv).choose

theorem actualPalmTaggedResidualLimitStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun lam:ℝ=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)):=
  (actualPalmTaggedFullPhysicalResidualLimitExists ρ hρ hρ1 p hp hpos k hv).choose_spec

theorem actualPalmTaggedResidualLimitCenteredDegree (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
    b ∅=0∧actualDegreeAtMost 2 b:=by
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  haveI:NeBot L:=by unfold L;infer_instance
  let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
  have h:=actualPalmTaggedResidualLimitStrong ρ hρ hρ1 p hp hpos k hv
  have hcoord (B:Finset Site):
      Tendsto (fun lam:ℝ=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k B) L (𝓝 (b B)):=
    ((actualPalmL2CoeffEval B).continuous.tendsto b).comp h
  refine ⟨?_,?_⟩
  · apply tendsto_nhds_unique (hcoord ∅)
    simp only [actualPalmResidualEmptyZero]
    exact tendsto_const_nhds
  · intro B hB
    apply tendsto_nhds_unique (hcoord B)
    simp only [actualPalmTaggedResidualDegree ρ hρ hρ1 p hp hpos _ k B hB]
    exact tendsto_const_nhds

theorem actualPalmTaggedResidualLimitTrueUnit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    ∀ᶠ lam:ℝ in nhdsWithin 0 (Ioi 0),∀a:GlobalCloudL2×GlobalCloudL2,
      a∈(actualPalmCylinderGraph ρ p).topologicalClosure→actualPalmGraphEnergy a≤1→
      ‖inner ℂ a.1 (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k-
        actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)‖<ε:=by
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  haveI:NeBot L:=by unfold L;infer_instance
  let f:=fun lam:ℝ=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k
  let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
  obtain ⟨P,hP,Q,hQ,hPQ⟩:=Filter.eventually_prod_iff.mp
    (actualPalmTaggedFullPhysicalResidualTrueUnitCauchy ρ hρ hρ1 p hp hpos hx hy k hv (ε/2) (by linarith))
  filter_upwards [hP] with lam hlam
  intro a ha hE
  have hcont:Continuous (fun mu:GlobalCloudL2=>‖inner ℂ a.1 (f lam-mu)‖):=
    (continuous_const.inner (continuous_const.sub continuous_id)).norm
  have hlim:Tendsto (fun mu:ℝ=>‖inner ℂ a.1 (f lam-f mu)‖) L (𝓝 ‖inner ℂ a.1 (f lam-b)‖):=
    (hcont.tendsto b).comp (actualPalmTaggedResidualLimitStrong ρ hρ hρ1 p hp hpos k hv)
  have hh:∀ᶠ mu:ℝ in L,‖inner ℂ a.1 (f lam-f mu)‖≤ε/2:=hQ.mono
    (fun mu hmu=>(hPQ hlam hmu a ha hE).le)
  exact (le_of_tendsto hlim hh).trans_lt (by linarith)

#print axioms actualPalmTaggedFullPhysicalResidualLimitExists
#print axioms actualPalmTaggedResidualLimitStrong
#print axioms actualPalmTaggedResidualLimitCenteredDegree
#print axioms actualPalmTaggedResidualLimitTrueUnit
end
end ASEPTwoPin
