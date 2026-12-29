import ASEPActualPalmMarkedRealTimeOrderedGrid
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRealTimeNextJoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)<t):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>(fun i=>actualPalmMarkedPathState a (τ i),actualPalmMarkedPathState a t))
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    (actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone).compProd
      ((actualPalmMarkedMarkovKernel p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le))).comap
        (fun h=>h (Fin.last n)) (measurable_pi_apply _)):=by
  let τ':Fin (n+2)→NNReal:=Fin.snoc (α:=fun _=>NNReal) τ t
  have hτ':StrictMono τ':=by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    induction i using Fin.lastCases with
    | last=>
      unfold τ'
      rw [Fin.snoc_castSucc]
      change τ (Fin.last n)<Fin.snoc (α:=fun _=>NNReal) τ t (Fin.last (n+1))
      rw [Fin.snoc_last]
      exact ht
    | cast i=>
      unfold τ'
      rw [Fin.snoc_castSucc,←Fin.castSucc_succ,Fin.snoc_castSucc]
      exact hτ (Fin.castSucc_lt_succ i)
  let f:=fun a:Fin (n+2)→ActualPalmMarkedState=>(Fin.init a,a (Fin.last (n+1)))
  have hf:Measurable f:=(measurable_pi_lambda (fun a:Fin (n+2)→ActualPalmMarkedState=>Fin.init a) fun i=>measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _)
  let r:=fun a:ActualPalmMarkedRealTimePath=>fun i=>actualPalmMarkedPathState a (τ' i)
  have hr:Measurable r:=measurable_pi_lambda _ fun i=>actualPalmMarkedPathStateMeasurable _
  have he:(fun a:ActualPalmMarkedRealTimePath=>(fun i=>actualPalmMarkedPathState a (τ i),actualPalmMarkedPathState a t))=f∘r:=by
    funext a
    apply Prod.ext
    · funext i
      change actualPalmMarkedPathState a (τ i)=actualPalmMarkedPathState a (τ' i.castSucc)
      unfold τ';rw [Fin.snoc_castSucc]
    · change actualPalmMarkedPathState a t=actualPalmMarkedPathState a (τ' (Fin.last (n+1)))
      unfold τ';rw [Fin.snoc_last]
  rw [he,←Measure.map_map hf hr]
  unfold r
  rw [actualPalmMarkedRealTimeOrderedGrid ρ hρ hρ1 p hp (n+1) τ' hτ',actualPalmMarkedFiniteGridLaw,actualPalmMarkedAppendLaw,Measure.map_map hf (actualPalmMarkedFinSnocMeasurable (n+1))]
  have H:f∘(fun q:(Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2)=id:=by
    funext q
    unfold f
    change (Fin.init (Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2),Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2 (Fin.last (n+1)))=q
    rw [Fin.init_snoc,Fin.snoc_last]
  rw [H,Measure.map_id]
  have hinit:Fin.init τ'=τ:=Fin.init_snoc _ _
  have hlast:τ' (Fin.last (n+1))=t:=Fin.snoc_last _ _
  have hprev:τ' (Fin.last n).castSucc=τ (Fin.last n):=Fin.snoc_castSucc _ _ _
  simp only [hinit,hlast,hprev]

theorem actualPalmMarkedRealTimeMarkovEvents (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)<t)
    (A:Set (Fin (n+1)→ActualPalmMarkedState)) (hA:MeasurableSet A) (B:Set ActualPalmMarkedState) (hB:MeasurableSet B):
    actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      (((fun a:ActualPalmMarkedRealTimePath=>fun i=>actualPalmMarkedPathState a (τ i)) ⁻¹' A)∩((fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedPathState a t) ⁻¹' B))=
    ∫⁻h in A,actualPalmMarkedTransitionMeasure p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le)) (h (Fin.last n)) B
      ∂actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp n τ hτ.monotone
  let K:=actualPalmMarkedMarkovKernel p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le))
  let K':Kernel (Fin (n+1)→ActualPalmMarkedState) ActualPalmMarkedState:=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K':=inferInstance
  let f:=fun a:ActualPalmMarkedRealTimePath=>(fun i=>actualPalmMarkedPathState a (τ i),actualPalmMarkedPathState a t)
  have hm:Measurable f:=(measurable_pi_lambda _ fun i=>actualPalmMarkedPathStateMeasurable _).prodMk
    (actualPalmMarkedPathStateMeasurable t)
  change actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp (f ⁻¹' (A×ˢB))=_
  rw [←Measure.map_apply hm (hA.prod hB)]
  change Measure.map (fun a:ActualPalmMarkedRealTimePath=>(fun i=>actualPalmMarkedPathState a (τ i),actualPalmMarkedPathState a t)) _ _=_
  rw [actualPalmMarkedRealTimeNextJoint ρ hρ hρ1 p hp n τ hτ t ht]
  exact Measure.compProd_apply_prod hA hB

#print axioms actualPalmMarkedRealTimeNextJoint
#print axioms actualPalmMarkedRealTimeMarkovEvents
end
end ASEPTwoPin
