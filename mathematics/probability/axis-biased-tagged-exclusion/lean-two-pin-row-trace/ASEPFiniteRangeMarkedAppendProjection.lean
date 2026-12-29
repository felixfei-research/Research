import ASEPFiniteRangeMarkedFiniteGridLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7500000

def asepFiniteRangeMarkedDropHistory (D:Finset Site) (n:ℕ) (k:Fin (n+2)) (a:Fin (n+2)→(ASEPFiniteRangeMarkedState D)):Fin (n+1)→(ASEPFiniteRangeMarkedState D):=fun i=>a (k.succAbove i)

theorem asepFiniteRangeMarkedDropHistoryMeasurable (D:Finset Site) (n:ℕ) (k:Fin (n+2)):Measurable (asepFiniteRangeMarkedDropHistory D n k):=
  measurable_pi_lambda _ fun i=>measurable_pi_apply _

theorem asepFiniteRangeMarkedDropHistoryLast (D:Finset Site) (n:ℕ):asepFiniteRangeMarkedDropHistory D n (Fin.last (n+1))=fun a=>Fin.init a:=by
  funext a i;unfold asepFiniteRangeMarkedDropHistory Fin.init;rw [Fin.succAbove_last]

theorem asepFiniteRangeMarkedDropHistorySnoc (D:Finset Site) (n:ℕ) (k:Fin (n+2)) (a:Fin (n+2)→(ASEPFiniteRangeMarkedState D)) (b:(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedDropHistory D (n+1) k.castSucc (Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) a b)=
      Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) (asepFiniteRangeMarkedDropHistory D n k a) b:=by
  funext i
  induction i using Fin.lastCases with
  | last=>
    have hh:k.castSucc.succAbove (Fin.last (n+1))=Fin.last (n+2):=by
      rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k)]
      rfl
    unfold asepFiniteRangeMarkedDropHistory
    rw [hh,Fin.snoc_last,Fin.snoc_last]
  | cast j=>
    have H:k.castSucc.succAbove j.castSucc=(k.succAbove j).castSucc:=by
      by_cases h:j.castSucc<k
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by exact_mod_cast h),Fin.succAbove_of_castSucc_lt _ _ h]
      · rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast le_of_not_gt h),Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
        rfl
    unfold asepFiniteRangeMarkedDropHistory
    rw [H,Fin.snoc_castSucc,Fin.snoc_castSucc]

theorem asepFiniteRangeMarkedDropHistoryPreservesLast (D:Finset Site) (n:ℕ) (k:Fin (n+1)) (a:Fin (n+2)→(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedDropHistory D n k.castSucc a (Fin.last n)=a (Fin.last (n+1)):=by
  unfold asepFiniteRangeMarkedDropHistory
  have H:k.castSucc.succAbove (Fin.last n)=Fin.last (n+1):=by
    rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k)];rfl
  rw [H]

theorem asepFiniteRangeMarkedAppendLawDropEarlier (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+2)→(ASEPFiniteRangeMarkedState D))) [IsProbabilityMeasure μ]
    (k:Fin (n+1)) (t:ℝ) (ht:0≤t):
    Measure.map (asepFiniteRangeMarkedDropHistory D (n+1) k.castSucc.castSucc)
      (asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp (n+1) μ t ht)=
      asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp n (Measure.map (asepFiniteRangeMarkedDropHistory D n k.castSucc) μ) t ht:=by
  let F:=asepFiniteRangeMarkedDropHistory D n k.castSucc
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp t ht
  let S':(Fin (n+1)→(ASEPFiniteRangeMarkedState D))→(ASEPFiniteRangeMarkedState D):=fun a=>a (Fin.last n)
  have hS':Measurable S':=measurable_pi_apply _
  have he:(fun a:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>a (Fin.last (n+1)))=S'∘F:=by
    funext a;exact (asepFiniteRangeMarkedDropHistoryPreservesLast D n k a).symm
  have hK:K.comap (fun a:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>a (Fin.last (n+1))) (measurable_pi_apply _)=K.comap (S'∘F) (hS'.comp (asepFiniteRangeMarkedDropHistoryMeasurable D n k.castSucc)):=by
    apply Kernel.ext;intro a;rw [Kernel.comap_apply,Kernel.comap_apply];exact congrArg K (congrFun he a)
  unfold asepFiniteRangeMarkedAppendLaw
  change Measure.map (asepFiniteRangeMarkedDropHistory D (n+1) k.castSucc.castSucc) (Measure.map _ (μ.compProd (K.comap (fun a:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>a (Fin.last (n+1))) (measurable_pi_apply _))))=_
  rw [hK,Measure.map_map (asepFiniteRangeMarkedDropHistoryMeasurable D (n+1) k.castSucc.castSucc) (asepFiniteRangeMarkedFinSnocMeasurable D (n+2))]
  have hm:Measurable (fun q:(Fin (n+2)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>(F q.1,q.2)):=((asepFiniteRangeMarkedDropHistoryMeasurable D n k.castSucc).comp measurable_fst).prodMk measurable_snd
  rw [←actualMarkovHistoryProjection μ F (asepFiniteRangeMarkedDropHistoryMeasurable D n k.castSucc) S' hS' K,
    Measure.map_map (asepFiniteRangeMarkedFinSnocMeasurable D (n+1)) hm]
  congr 1
  funext q
  exact asepFiniteRangeMarkedDropHistorySnoc D n k.castSucc q.1 q.2

theorem asepFiniteRangeMarkedTwoGridCollapse (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    {A:Type*} [MeasurableSpace A] (μ:Measure A) [IsProbabilityMeasure μ] (S:A→(ASEPFiniteRangeMarkedState D)) (hS:Measurable S)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    Measure.map (fun q:(A×(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>(q.1.1,q.2))
      ((μ.compProd ((asepFiniteRangeMarkedMarkovKernel D p hp t ht).comap S hS)).compProd
        ((asepFiniteRangeMarkedMarkovKernel D p hp u hu).comap Prod.snd measurable_snd))=
    μ.compProd ((asepFiniteRangeMarkedMarkovKernel D p hp (t+u) (add_nonneg ht hu)).comap S hS):=by
  rw [actualMarkovHistoryCollapse,asepFiniteRangeMarkedMarkovKernelComp]

theorem asepFiniteRangeMarkedAppendLawDropPenultimate (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) [IsProbabilityMeasure μ]
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    Measure.map (asepFiniteRangeMarkedDropHistory D (n+1) (Fin.last (n+1)).castSucc)
      (asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp (n+1) (asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp n μ t ht) u hu)=
      asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp n μ (t+u) (add_nonneg ht hu):=by
  let S:(Fin (n+1)→(ASEPFiniteRangeMarkedState D))→(ASEPFiniteRangeMarkedState D):=fun a=>a (Fin.last n)
  have hS:Measurable S:=measurable_pi_apply _
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp t ht
  let L:=asepFiniteRangeMarkedMarkovKernel D p hp u hu
  let ν:=μ.compProd (K.comap S hS)
  haveI:IsProbabilityMeasure ν:=inferInstance
  let F:=fun q:(Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2
  let H:((Fin (n+2)→(ASEPFiniteRangeMarkedState D)))→(ASEPFiniteRangeMarkedState D):=fun a=>a (Fin.last (n+1))
  have hH:Measurable H:=measurable_pi_apply _
  have hF:Measurable F:=asepFiniteRangeMarkedFinSnocMeasurable D (n+1)
  have he:H∘F=Prod.snd:=by funext q;change Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2 (Fin.last (n+1))=q.2;rw [Fin.snoc_last]
  unfold asepFiniteRangeMarkedAppendLaw
  change Measure.map (asepFiniteRangeMarkedDropHistory D (n+1) (Fin.last (n+1)).castSucc)
    (Measure.map (fun q:(Fin (n+2)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2)
      ((Measure.map F ν).compProd (L.comap H hH)))=_
  rw [←actualMarkovHistoryProjection ν F hF H hH L]
  have heK:L.comap (H∘F) (hH.comp hF)=L.comap Prod.snd measurable_snd:=by apply Kernel.ext;intro q;rw [Kernel.comap_apply,Kernel.comap_apply];exact congrArg L (congrFun he q)
  rw [heK]
  have hmap:Measurable (fun q:((Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>(F q.1,q.2)):=(hF.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map (asepFiniteRangeMarkedFinSnocMeasurable D (n+2)) hmap,
    Measure.map_map (asepFiniteRangeMarkedDropHistoryMeasurable D (n+1) _) ((asepFiniteRangeMarkedFinSnocMeasurable D (n+2)).comp hmap)]
  have hc:Measurable (fun q:((Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>(q.1.1,q.2)):=(measurable_fst.comp measurable_fst).prodMk measurable_snd
  rw [←asepFiniteRangeMarkedTwoGridCollapse D ρ hρ hρ1 p hp μ S hS t u ht hu,
    Measure.map_map (asepFiniteRangeMarkedFinSnocMeasurable D (n+1)) hc]
  congr 1
  funext q
  change asepFiniteRangeMarkedDropHistory D (n+1) (Fin.last (n+1)).castSucc (Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) (F q.1) q.2)=Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1.1 q.2
  rw [asepFiniteRangeMarkedDropHistorySnoc,asepFiniteRangeMarkedDropHistoryLast]
  unfold F
  congr 1;exact Fin.init_snoc _ _

#print axioms asepFiniteRangeMarkedDropHistorySnoc
#print axioms asepFiniteRangeMarkedDropHistoryPreservesLast
#print axioms asepFiniteRangeMarkedAppendLawDropEarlier
#print axioms asepFiniteRangeMarkedAppendLawDropPenultimate
end
end ASEPTwoPin
