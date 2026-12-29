import ASEPFiniteRangeMarkedMixedTagFirstJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedPathStrictPair (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s t:NNReal) (hst:s<t):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedPathState D a s,asepFiniteRangeMarkedPathState D a t))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    (asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp s s.2).compProd (asepFiniteRangeMarkedMarkovKernel D p hp ((t:ℝ)-(s:ℝ)) (sub_nonneg.mpr (by exact_mod_cast hst.le))):=by
  let τ:Fin 2→NNReal:=![s,t]
  have hτ:StrictMono τ:=by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi:i=0:=Subsingleton.elim _ _
    subst i
    exact hst
  let μ:=asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp s s.2
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp ((t:ℝ)-(s:ℝ)) (sub_nonneg.mpr (by exact_mod_cast hst.le))
  let f:=fun η:(ASEPFiniteRangeMarkedState D)=>fun _:Fin 1=>η
  let g:=fun a:Fin 1→(ASEPFiniteRangeMarkedState D)=>a 0
  let F:=fun a:Fin 2→(ASEPFiniteRangeMarkedState D)=>(a 0,a 1)
  have hF:Measurable F:=(measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hr:Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun (i:Fin 2)=>asepFiniteRangeMarkedPathState D a (τ i)):=measurable_pi_lambda _ fun i=>asepFiniteRangeMarkedPathStateMeasurable D _
  change Measure.map (F∘(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun (i:Fin 2)=>asepFiniteRangeMarkedPathState D a (τ i))) _=_
  rw [←Measure.map_map hF hr,asepFiniteRangeMarkedRealTimeOrderedGrid D ρ hρ hρ1 p hp 1 τ hτ]
  unfold asepFiniteRangeMarkedFiniteGridLaw asepFiniteRangeMarkedAppendLaw
  change Measure.map F (Measure.map (fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2)
    ((Measure.map f μ).compProd (K.comap g (measurable_pi_apply _))))=μ.compProd K
  rw [Measure.map_map hF (asepFiniteRangeMarkedFinSnocMeasurable D 1)]
  have he:F ∘ (fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2)=
      fun q=>(g q.1,q.2):=by
    funext q
    apply Prod.ext
    · unfold F g
      change Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2 ((0:Fin 1).castSucc)=q.1 0
      exact Fin.snoc_castSucc _ _ _
    · change Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2 (Fin.last 1)=q.2
      exact Fin.snoc_last _ _
  rw [he]
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_id
  have hg:Measurable g:=measurable_pi_apply _
  have hgf:g∘f=id:=rfl
  have hgm:Measure.map g (Measure.map f μ)=μ:=by rw [Measure.map_map hg hf,hgf,Measure.map_id]
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedInitialAtProbability D ρ hρ hρ1 p hp s s.2
  haveI:IsProbabilityMeasure (Measure.map f μ):=⟨by rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have H:=actualMarkovHistoryProjection (Measure.map f μ) g hg id measurable_id K
  change Measure.map (fun q=>(g q.1,q.2)) ((Measure.map f μ).compProd (K.comap g hg))=
      (Measure.map g (Measure.map f μ)).compProd (K.comap id measurable_id) at H
  rw [hgm,Kernel.comap_id] at H
  exact H

theorem asepFiniteRangeMarkedRegularizedStrictPair (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
     (s t:NNReal) (hst:s<t):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedJointRegularization D a s,asepFiniteRangeMarkedJointRegularization D a t))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    (asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp s s.2).compProd (asepFiniteRangeMarkedMarkovKernel D p hp ((t:ℝ)-(s:ℝ)) (sub_nonneg.mpr (by exact_mod_cast hst.le))):=by
  rw [←asepFiniteRangeMarkedPathStrictPair D ρ hρ hρ1 p hp s t hst]
  apply Measure.map_congr
  filter_upwards [asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp s,asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp t] with a hs ht
  rw [hs,ht]

#print axioms asepFiniteRangeMarkedPathStrictPair
#print axioms asepFiniteRangeMarkedRegularizedStrictPair
end
end ASEPTwoPin
