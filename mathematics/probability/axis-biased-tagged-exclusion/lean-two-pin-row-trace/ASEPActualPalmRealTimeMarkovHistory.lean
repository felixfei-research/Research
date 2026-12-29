import ASEPActualPalmCadlagProductLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRealTimeNextJoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:StrictMono τ) (t:ℝ) (ht:τ (Fin.last n)<t):
    Measure.map (fun a:ActualPalmRealTimePath=>(fun i x=>a (τ i,x),fun x:Site=>a (t,x)))
      (actualPalmRealTimeMeasure ρ hρ hρ1 p hp)=
    (actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone).compProd
      ((actualPalmMarkovKernel ρ hρ hρ1 p hp (t-τ (Fin.last n)) (sub_nonneg.mpr ht.le)).comap
        (fun h=>h (Fin.last n)) (measurable_pi_apply _)):=by
  let τ':Fin (n+2)→ℝ:=Fin.snoc (α:=fun _=>ℝ) τ t
  have hτ':StrictMono τ':=by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    induction i using Fin.lastCases with
    | last=>
      unfold τ'
      rw [Fin.snoc_castSucc]
      change τ (Fin.last n)<Fin.snoc (α:=fun _=>ℝ) τ t (Fin.last (n+1))
      rw [Fin.snoc_last]
      exact ht
    | cast i=>
      unfold τ'
      rw [Fin.snoc_castSucc,←Fin.castSucc_succ,Fin.snoc_castSucc]
      exact hτ (Fin.castSucc_lt_succ i)
  let f:=fun a:Fin (n+2)→ActualPalmConfig=>(Fin.init a,a (Fin.last (n+1)))
  have hf:Measurable f:=(measurable_pi_lambda (fun a:Fin (n+2)→ActualPalmConfig=>Fin.init a) fun i=>measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _)
  let r:=fun a:ActualPalmRealTimePath=>fun i x=>a (τ' i,x)
  have hr:Measurable r:=measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun x=>measurable_pi_apply _
  have he:(fun a:ActualPalmRealTimePath=>(fun i x=>a (τ i,x),fun x:Site=>a (t,x)))=f∘r:=by
    funext a
    apply Prod.ext
    · funext i x
      change a (τ i,x)=a (τ' i.castSucc,x)
      unfold τ';rw [Fin.snoc_castSucc]
    · funext x
      change a (t,x)=a (τ' (Fin.last (n+1)),x)
      unfold τ';rw [Fin.snoc_last]
  rw [he,←Measure.map_map hf hr]
  unfold r
  rw [actualPalmRealTimeOrderedGrid ρ hρ hρ1 p hp (n+1) τ' hτ',actualPalmFiniteGridLaw,actualPalmAppendLaw,Measure.map_map hf (actualPalmFinSnocMeasurable (n+1))]
  have H:f∘(fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)=id:=by
    funext q
    unfold f
    change (Fin.init (Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2),Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2 (Fin.last (n+1)))=q
    rw [Fin.init_snoc,Fin.snoc_last]
  rw [H,Measure.map_id]
  have hinit:Fin.init τ'=τ:=Fin.init_snoc _ _
  have hlast:τ' (Fin.last (n+1))=t:=Fin.snoc_last _ _
  have hprev:τ' (Fin.last n).castSucc=τ (Fin.last n):=Fin.snoc_castSucc _ _ _
  simp only [hinit,hlast,hprev]

theorem actualPalmRealTimeMarkovEvents (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:StrictMono τ) (t:ℝ) (ht:τ (Fin.last n)<t)
    (A:Set (Fin (n+1)→ActualPalmConfig)) (hA:MeasurableSet A) (B:Set ActualPalmConfig) (hB:MeasurableSet B):
    actualPalmRealTimeMeasure ρ hρ hρ1 p hp
      (((fun a:ActualPalmRealTimePath=>fun i x=>a (τ i,x)) ⁻¹' A)∩((fun a:ActualPalmRealTimePath=>fun x:Site=>a (t,x)) ⁻¹' B))=
    ∫⁻h in A,actualPalmTransitionMeasure ρ hρ hρ1 p hp (t-τ (Fin.last n)) (sub_nonneg.mpr ht.le) (h (Fin.last n)) B
      ∂actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsProbabilityMeasure μ:=actualPalmFiniteGridProbability ρ hρ hρ1 p hp n τ hτ.monotone
  let K:=actualPalmMarkovKernel ρ hρ hρ1 p hp (t-τ (Fin.last n)) (sub_nonneg.mpr ht.le)
  let K':Kernel (Fin (n+1)→ActualPalmConfig) ActualPalmConfig:=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K':=inferInstance
  let f:=fun a:ActualPalmRealTimePath=>(fun i x=>a (τ i,x),fun x:Site=>a (t,x))
  have hm:Measurable f:=(measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun x=>measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun x=>measurable_pi_apply _)
  change actualPalmRealTimeMeasure ρ hρ hρ1 p hp (f ⁻¹' (A×ˢB))=_
  rw [←Measure.map_apply hm (hA.prod hB)]
  change Measure.map (fun a:ActualPalmRealTimePath=>(fun i x=>a (τ i,x),fun x:Site=>a (t,x))) _ _=_
  rw [actualPalmRealTimeNextJoint ρ hρ hρ1 p hp n τ hτ t ht]
  exact Measure.compProd_apply_prod hA hB

#print axioms actualPalmRealTimeNextJoint
#print axioms actualPalmRealTimeMarkovEvents
end
end ASEPTwoPin
