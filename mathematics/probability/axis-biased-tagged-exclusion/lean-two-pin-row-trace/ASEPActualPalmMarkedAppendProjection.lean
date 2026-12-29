import ASEPActualPalmMarkedFiniteGridLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7500000

def actualPalmMarkedDropHistory (n:ℕ) (k:Fin (n+2)) (a:Fin (n+2)→ActualPalmMarkedState):Fin (n+1)→ActualPalmMarkedState:=fun i=>a (k.succAbove i)

theorem actualPalmMarkedDropHistoryMeasurable (n:ℕ) (k:Fin (n+2)):Measurable (actualPalmMarkedDropHistory n k):=
  measurable_pi_lambda _ fun i=>measurable_pi_apply _

theorem actualPalmMarkedDropHistoryLast (n:ℕ):actualPalmMarkedDropHistory n (Fin.last (n+1))=fun a=>Fin.init a:=by
  funext a i;unfold actualPalmMarkedDropHistory Fin.init;rw [Fin.succAbove_last]

theorem actualPalmMarkedDropHistorySnoc (n:ℕ) (k:Fin (n+2)) (a:Fin (n+2)→ActualPalmMarkedState) (b:ActualPalmMarkedState):
    actualPalmMarkedDropHistory (n+1) k.castSucc (Fin.snoc (α:=fun _=>ActualPalmMarkedState) a b)=
      Fin.snoc (α:=fun _=>ActualPalmMarkedState) (actualPalmMarkedDropHistory n k a) b:=by
  funext i
  induction i using Fin.lastCases with
  | last=>
    have hh:k.castSucc.succAbove (Fin.last (n+1))=Fin.last (n+2):=by
      rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k)]
      rfl
    unfold actualPalmMarkedDropHistory
    rw [hh,Fin.snoc_last,Fin.snoc_last]
  | cast j=>
    have H:k.castSucc.succAbove j.castSucc=(k.succAbove j).castSucc:=by
      by_cases h:j.castSucc<k
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by exact_mod_cast h),Fin.succAbove_of_castSucc_lt _ _ h]
      · rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast le_of_not_gt h),Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
        rfl
    unfold actualPalmMarkedDropHistory
    rw [H,Fin.snoc_castSucc,Fin.snoc_castSucc]

theorem actualPalmMarkedDropHistoryPreservesLast (n:ℕ) (k:Fin (n+1)) (a:Fin (n+2)→ActualPalmMarkedState):
    actualPalmMarkedDropHistory n k.castSucc a (Fin.last n)=a (Fin.last (n+1)):=by
  unfold actualPalmMarkedDropHistory
  have H:k.castSucc.succAbove (Fin.last n)=Fin.last (n+1):=by
    rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k)];rfl
  rw [H]

theorem actualPalmMarkedAppendLawDropEarlier (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+2)→ActualPalmMarkedState)) [IsProbabilityMeasure μ]
    (k:Fin (n+1)) (t:ℝ) (ht:0≤t):
    Measure.map (actualPalmMarkedDropHistory (n+1) k.castSucc.castSucc)
      (actualPalmMarkedAppendLaw ρ hρ hρ1 p hp (n+1) μ t ht)=
      actualPalmMarkedAppendLaw ρ hρ hρ1 p hp n (Measure.map (actualPalmMarkedDropHistory n k.castSucc) μ) t ht:=by
  let F:=actualPalmMarkedDropHistory n k.castSucc
  let K:=actualPalmMarkedMarkovKernel p hp t ht
  let S':(Fin (n+1)→ActualPalmMarkedState)→ActualPalmMarkedState:=fun a=>a (Fin.last n)
  have hS':Measurable S':=measurable_pi_apply _
  have he:(fun a:Fin (n+2)→ActualPalmMarkedState=>a (Fin.last (n+1)))=S'∘F:=by
    funext a;exact (actualPalmMarkedDropHistoryPreservesLast n k a).symm
  have hK:K.comap (fun a:Fin (n+2)→ActualPalmMarkedState=>a (Fin.last (n+1))) (measurable_pi_apply _)=K.comap (S'∘F) (hS'.comp (actualPalmMarkedDropHistoryMeasurable n k.castSucc)):=by
    apply Kernel.ext;intro a;rw [Kernel.comap_apply,Kernel.comap_apply];exact congrArg K (congrFun he a)
  unfold actualPalmMarkedAppendLaw
  change Measure.map (actualPalmMarkedDropHistory (n+1) k.castSucc.castSucc) (Measure.map _ (μ.compProd (K.comap (fun a:Fin (n+2)→ActualPalmMarkedState=>a (Fin.last (n+1))) (measurable_pi_apply _))))=_
  rw [hK,Measure.map_map (actualPalmMarkedDropHistoryMeasurable (n+1) k.castSucc.castSucc) (actualPalmMarkedFinSnocMeasurable (n+2))]
  have hm:Measurable (fun q:(Fin (n+2)→ActualPalmMarkedState)×ActualPalmMarkedState=>(F q.1,q.2)):=((actualPalmMarkedDropHistoryMeasurable n k.castSucc).comp measurable_fst).prodMk measurable_snd
  rw [←actualMarkovHistoryProjection μ F (actualPalmMarkedDropHistoryMeasurable n k.castSucc) S' hS' K,
    Measure.map_map (actualPalmMarkedFinSnocMeasurable (n+1)) hm]
  congr 1
  funext q
  exact actualPalmMarkedDropHistorySnoc n k.castSucc q.1 q.2

theorem actualPalmMarkedTwoGridCollapse (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    {A:Type*} [MeasurableSpace A] (μ:Measure A) [IsProbabilityMeasure μ] (S:A→ActualPalmMarkedState) (hS:Measurable S)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    Measure.map (fun q:(A×ActualPalmMarkedState)×ActualPalmMarkedState=>(q.1.1,q.2))
      ((μ.compProd ((actualPalmMarkedMarkovKernel p hp t ht).comap S hS)).compProd
        ((actualPalmMarkedMarkovKernel p hp u hu).comap Prod.snd measurable_snd))=
    μ.compProd ((actualPalmMarkedMarkovKernel p hp (t+u) (add_nonneg ht hu)).comap S hS):=by
  rw [actualMarkovHistoryCollapse,actualPalmMarkedMarkovKernelComp]

theorem actualPalmMarkedAppendLawDropPenultimate (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→ActualPalmMarkedState)) [IsProbabilityMeasure μ]
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    Measure.map (actualPalmMarkedDropHistory (n+1) (Fin.last (n+1)).castSucc)
      (actualPalmMarkedAppendLaw ρ hρ hρ1 p hp (n+1) (actualPalmMarkedAppendLaw ρ hρ hρ1 p hp n μ t ht) u hu)=
      actualPalmMarkedAppendLaw ρ hρ hρ1 p hp n μ (t+u) (add_nonneg ht hu):=by
  let S:(Fin (n+1)→ActualPalmMarkedState)→ActualPalmMarkedState:=fun a=>a (Fin.last n)
  have hS:Measurable S:=measurable_pi_apply _
  let K:=actualPalmMarkedMarkovKernel p hp t ht
  let L:=actualPalmMarkedMarkovKernel p hp u hu
  let ν:=μ.compProd (K.comap S hS)
  haveI:IsProbabilityMeasure ν:=inferInstance
  let F:=fun q:(Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2
  let H:((Fin (n+2)→ActualPalmMarkedState))→ActualPalmMarkedState:=fun a=>a (Fin.last (n+1))
  have hH:Measurable H:=measurable_pi_apply _
  have hF:Measurable F:=actualPalmMarkedFinSnocMeasurable (n+1)
  have he:H∘F=Prod.snd:=by funext q;change Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2 (Fin.last (n+1))=q.2;rw [Fin.snoc_last]
  unfold actualPalmMarkedAppendLaw
  change Measure.map (actualPalmMarkedDropHistory (n+1) (Fin.last (n+1)).castSucc)
    (Measure.map (fun q:(Fin (n+2)→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2)
      ((Measure.map F ν).compProd (L.comap H hH)))=_
  rw [←actualMarkovHistoryProjection ν F hF H hH L]
  have heK:L.comap (H∘F) (hH.comp hF)=L.comap Prod.snd measurable_snd:=by apply Kernel.ext;intro q;rw [Kernel.comap_apply,Kernel.comap_apply];exact congrArg L (congrFun he q)
  rw [heK]
  have hmap:Measurable (fun q:((Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState)×ActualPalmMarkedState=>(F q.1,q.2)):=(hF.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map (actualPalmMarkedFinSnocMeasurable (n+2)) hmap,
    Measure.map_map (actualPalmMarkedDropHistoryMeasurable (n+1) _) ((actualPalmMarkedFinSnocMeasurable (n+2)).comp hmap)]
  have hc:Measurable (fun q:((Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState)×ActualPalmMarkedState=>(q.1.1,q.2)):=(measurable_fst.comp measurable_fst).prodMk measurable_snd
  rw [←actualPalmMarkedTwoGridCollapse ρ hρ hρ1 p hp μ S hS t u ht hu,
    Measure.map_map (actualPalmMarkedFinSnocMeasurable (n+1)) hc]
  congr 1
  funext q
  change actualPalmMarkedDropHistory (n+1) (Fin.last (n+1)).castSucc (Fin.snoc (α:=fun _=>ActualPalmMarkedState) (F q.1) q.2)=Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1.1 q.2
  rw [actualPalmMarkedDropHistorySnoc,actualPalmMarkedDropHistoryLast]
  unfold F
  congr 1;exact Fin.init_snoc _ _

#print axioms actualPalmMarkedDropHistorySnoc
#print axioms actualPalmMarkedDropHistoryPreservesLast
#print axioms actualPalmMarkedAppendLawDropEarlier
#print axioms actualPalmMarkedAppendLawDropPenultimate
end
end ASEPTwoPin
