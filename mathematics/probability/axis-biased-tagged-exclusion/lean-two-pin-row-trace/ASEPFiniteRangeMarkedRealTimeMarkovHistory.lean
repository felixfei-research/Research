import ASEPFiniteRangeMarkedRealTimeOrderedGrid
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRealTimeNextJoint (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)<t):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(fun i=>asepFiniteRangeMarkedPathState D a (τ i),asepFiniteRangeMarkedPathState D a t))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    (asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone).compProd
      ((asepFiniteRangeMarkedMarkovKernel D p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le))).comap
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
  let f:=fun a:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>(Fin.init a,a (Fin.last (n+1)))
  have hf:Measurable f:=(measurable_pi_lambda (fun a:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>Fin.init a) fun i=>measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _)
  let r:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedPathState D a (τ' i)
  have hr:Measurable r:=measurable_pi_lambda _ fun i=>asepFiniteRangeMarkedPathStateMeasurable D _
  have he:(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(fun i=>asepFiniteRangeMarkedPathState D a (τ i),asepFiniteRangeMarkedPathState D a t))=f∘r:=by
    funext a
    apply Prod.ext
    · funext i
      change asepFiniteRangeMarkedPathState D a (τ i)=asepFiniteRangeMarkedPathState D a (τ' i.castSucc)
      unfold τ';rw [Fin.snoc_castSucc]
    · change asepFiniteRangeMarkedPathState D a t=asepFiniteRangeMarkedPathState D a (τ' (Fin.last (n+1)))
      unfold τ';rw [Fin.snoc_last]
  rw [he,←Measure.map_map hf hr]
  unfold r
  rw [asepFiniteRangeMarkedRealTimeOrderedGrid D ρ hρ hρ1 p hp (n+1) τ' hτ',asepFiniteRangeMarkedFiniteGridLaw,asepFiniteRangeMarkedAppendLaw,Measure.map_map hf (asepFiniteRangeMarkedFinSnocMeasurable D (n+1))]
  have H:f∘(fun q:(Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2)=id:=by
    funext q
    unfold f
    change (Fin.init (Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2),Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2 (Fin.last (n+1)))=q
    rw [Fin.init_snoc,Fin.snoc_last]
  rw [H,Measure.map_id]
  have hinit:Fin.init τ'=τ:=Fin.init_snoc _ _
  have hlast:τ' (Fin.last (n+1))=t:=Fin.snoc_last _ _
  have hprev:τ' (Fin.last n).castSucc=τ (Fin.last n):=Fin.snoc_castSucc _ _ _
  simp only [hinit,hlast,hprev]

theorem asepFiniteRangeMarkedRealTimeMarkovEvents (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (t:NNReal) (ht:τ (Fin.last n)<t)
    (A:Set (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (hA:MeasurableSet A) (B:Set (ASEPFiniteRangeMarkedState D)) (hB:MeasurableSet B):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      (((fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedPathState D a (τ i)) ⁻¹' A)∩((fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedPathState D a t) ⁻¹' B))=
    ∫⁻h in A,asepFiniteRangeMarkedTransitionMeasure D p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le)) (h (Fin.last n)) B
      ∂asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let μ:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n τ hτ.monotone
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp ((t:ℝ)-(τ (Fin.last n):ℝ)) (sub_nonneg.mpr (by exact_mod_cast ht.le))
  let K':Kernel (Fin (n+1)→(ASEPFiniteRangeMarkedState D)) (ASEPFiniteRangeMarkedState D):=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K':=inferInstance
  let f:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(fun i=>asepFiniteRangeMarkedPathState D a (τ i),asepFiniteRangeMarkedPathState D a t)
  have hm:Measurable f:=(measurable_pi_lambda _ fun i=>asepFiniteRangeMarkedPathStateMeasurable D _).prodMk
    (asepFiniteRangeMarkedPathStateMeasurable D t)
  change asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (f ⁻¹' (A×ˢB))=_
  rw [←Measure.map_apply hm (hA.prod hB)]
  change Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(fun i=>asepFiniteRangeMarkedPathState D a (τ i),asepFiniteRangeMarkedPathState D a t)) _ _=_
  rw [asepFiniteRangeMarkedRealTimeNextJoint D ρ hρ hρ1 p hp n τ hτ t ht]
  exact Measure.compProd_apply_prod hA hB

#print axioms asepFiniteRangeMarkedRealTimeNextJoint
#print axioms asepFiniteRangeMarkedRealTimeMarkovEvents
end
end ASEPTwoPin
