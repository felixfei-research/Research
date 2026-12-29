import ASEPActualPalmGridTimeReversalMeasure
import ASEPActualPalmMarkedRegularizedEnvironmentPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

theorem actualPalmFiniteGridTranslate (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ) (r:ℝ):
    actualPalmFiniteGridLaw ρ hρ hρ1 p hp n (fun i=>r+τ i) (fun i j h=>add_le_add_left (hτ h) r)=
      actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [actualPalmFiniteGridLaw,actualPalmFiniteGridLaw]
    have H:=ih (Fin.init τ) (fun i j h=>hτ h)
    change actualPalmFiniteGridLaw ρ hρ hρ1 p hp n (Fin.init (fun i=>r+τ i)) _=actualPalmFiniteGridLaw ρ hρ hρ1 p hp n (Fin.init τ) _ at H
    rw [H]
    congr 1
    ring

theorem actualPalmMarkedEnvRegularizedFiniteGrid (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun i=>actualPalmMarkedEnvRegularization a (τ i))
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    actualPalmFiniteGridLaw ρ hρ hρ1 p hp n (fun i=>(τ i:ℝ)) (fun i j h=>by exact_mod_cast hτ.monotone h):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let f:=fun a:ActualPalmNonnegPath=>fun (i:Fin (n+1)) (x:Site)=>a (τ i,x)
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have H:Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun i=>actualPalmMarkedEnvRegularization a (τ i)) μ=
      Measure.map (f∘actualPalmMarkedEnvPath) μ:=by
    apply Measure.map_congr
    have hAll:∀ᵐa ∂μ,∀i:Fin (n+1),actualPalmMarkedJointRegularization a (τ i)=actualPalmMarkedPathState a (τ i):=by
      rw [ae_all_iff]
      exact fun i=>actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos (τ i)
    filter_upwards [hAll] with a ha
    funext i
    exact congrArg Prod.fst (ha i)
  rw [H,←Measure.map_map hf actualPalmMarkedEnvPathMeasurable,actualPalmMarkedEnvPathLaw,Measure.map_map hf actualPalmNonnegPathRestrictMeasurable]
  exact actualPalmRealTimeOrderedGrid ρ hρ hρ1 p hp n (fun i=>(τ i:ℝ)) (fun i j h=>by exact_mod_cast hτ h)

theorem actualPalmMarkedEnvRegularizedReversedFiniteGrid (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (r:NNReal) (hr:∀i,τ i≤r):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun i=>actualPalmMarkedEnvRegularization a (r-τ i))
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun i=>actualPalmMarkedEnvRegularization a (τ i))
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)):=by
  let σ:=fun (i:Fin (n+1))=>r-τ i.rev
  have hσ:StrictMono σ:=by
    intro i j hij
    have H:τ j.rev<τ i.rev:=hτ (Fin.rev_lt_rev.mpr hij)
    change r-τ i.rev<r-τ j.rev
    exact tsub_lt_tsub_left_of_le (hr _) H
  let rev:=fun a:Fin (n+1)→ActualPalmConfig=>fun (i:Fin (n+1))=>a i.rev
  have hrev:Measurable rev:=measurable_pi_lambda _ fun i=>measurable_pi_apply i.rev
  let F:=fun a:ActualPalmMarkedRealTimePath=>fun (i:Fin (n+1))=>actualPalmMarkedEnvRegularization a (σ i)
  have hF:Measurable F:=measurable_pi_lambda _ fun i=>actualPalmMarkedEnvRegularizationMeasurable (σ i)
  have he:(fun a:ActualPalmMarkedRealTimePath=>fun (i:Fin (n+1))=>actualPalmMarkedEnvRegularization a (r-τ i))=rev∘F:=by
    funext a i
    simp [rev,F,σ]
  rw [he,←Measure.map_map hrev hF]
  unfold F
  rw [actualPalmMarkedEnvRegularizedFiniteGrid ρ hρ hρ1 p hp hpos n σ hσ]
  unfold rev
  rw [actualPalmFiniteGridTimeReversal ρ hρ hρ1 p hp hpos]
  rw [actualPalmMarkedEnvRegularizedFiniteGrid ρ hρ hρ1 _ _ (actualPalmReflectRatePositiveSum p hp hpos) n τ hτ]
  have he':(fun i:Fin (n+1)=> -((σ i.rev:NNReal):ℝ))=(fun i=>(-(r:ℝ))+(τ i:ℝ)):=by
    funext i
    simp [σ,NNReal.coe_sub (hr i)]
    ring
  calc
    _=actualPalmFiniteGridLaw ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) n (fun i=>(-(r:ℝ))+(τ i:ℝ)) (fun i j h=>add_le_add_left (by exact_mod_cast hτ.monotone h) _) := by congr 1
    _=_:=actualPalmFiniteGridTranslate _ _ _ _ _ n (fun i=>(τ i:ℝ)) (fun i j h=>by exact_mod_cast hτ.monotone h) (-(r:ℝ))

#print axioms actualPalmFiniteGridTranslate
#print axioms actualPalmMarkedEnvRegularizedFiniteGrid
#print axioms actualPalmMarkedEnvRegularizedReversedFiniteGrid
end
end ASEPTwoPin
