import ASEPActualPalmRealTimeOrderedGrid
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRealTimeStrictPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s t:ℝ) (hst:s<t):
    Measure.map (fun a:ActualPalmRealTimePath=>(fun x:Site=>a (s,x),fun x:Site=>a (t,x)))
      (actualPalmRealTimeMeasure ρ hρ hρ1 p hp)=
    (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (actualPalmMarkovKernel ρ hρ hρ1 p hp (t-s) (sub_nonneg.mpr hst.le)):=by
  let τ:Fin 2→ℝ:=![s,t]
  have hτ:StrictMono τ:=by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi:i=0:=Subsingleton.elim _ _
    subst i
    exact hst
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let K:=actualPalmMarkovKernel ρ hρ hρ1 p hp (t-s) (sub_nonneg.mpr hst.le)
  let f:=fun η:ActualPalmConfig=>fun _:Fin 1=>η
  let g:=fun a:Fin 1→ActualPalmConfig=>a 0
  let F:=fun a:Fin 2→ActualPalmConfig=>(a 0,a 1)
  have hF:Measurable F:=(measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hr:Measurable (fun a:ActualPalmRealTimePath=>fun (i:Fin 2) (x:Site)=>a (τ i,x)):=measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun x=>measurable_pi_apply _
  change Measure.map (F∘(fun a:ActualPalmRealTimePath=>fun (i:Fin 2) (x:Site)=>a (τ i,x))) _=_
  rw [←Measure.map_map hF hr,actualPalmRealTimeOrderedGrid ρ hρ hρ1 p hp 1 τ hτ]
  unfold actualPalmFiniteGridLaw actualPalmAppendLaw
  change Measure.map F (Measure.map (fun q:(Fin 1→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)
    ((Measure.map f μ).compProd (K.comap g (measurable_pi_apply _))))=μ.compProd K
  rw [Measure.map_map hF (actualPalmFinSnocMeasurable 1)]
  have he:F ∘ (fun q:(Fin 1→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)=
      fun q=>(g q.1,q.2):=by
    funext q
    apply Prod.ext
    · unfold F g
      change Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2 ((0:Fin 1).castSucc)=q.1 0
      exact Fin.snoc_castSucc _ _ _
    · change Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2 (Fin.last 1)=q.2
      exact Fin.snoc_last _ _
  rw [he]
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_id
  have hg:Measurable g:=measurable_pi_apply _
  have hgf:g∘f=id:=rfl
  have hgm:Measure.map g (Measure.map f μ)=μ:=by rw [Measure.map_map hg hf,hgf,Measure.map_id]
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  haveI:IsProbabilityMeasure (Measure.map f μ):=⟨by rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have H:=actualMarkovHistoryProjection (Measure.map f μ) g hg id measurable_id K
  change Measure.map (fun q=>(g q.1,q.2)) ((Measure.map f μ).compProd (K.comap g hg))=
      (Measure.map g (Measure.map f μ)).compProd (K.comap id measurable_id) at H
  rw [hgm,Kernel.comap_id] at H
  exact H

#print axioms actualPalmRealTimeStrictPair
end
end ASEPTwoPin
