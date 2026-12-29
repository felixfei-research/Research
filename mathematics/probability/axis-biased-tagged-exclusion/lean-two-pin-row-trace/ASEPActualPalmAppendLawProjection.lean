import ASEPActualPalmFiniteGridLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7500000

def actualPalmDropHistory (n:ℕ) (k:Fin (n+2)) (a:Fin (n+2)→ActualPalmConfig):Fin (n+1)→ActualPalmConfig:=fun i=>a (k.succAbove i)

theorem actualPalmDropHistoryMeasurable (n:ℕ) (k:Fin (n+2)):Measurable (actualPalmDropHistory n k):=
  measurable_pi_lambda _ fun i=>measurable_pi_apply _

theorem actualPalmDropHistoryLast (n:ℕ):actualPalmDropHistory n (Fin.last (n+1))=fun a=>Fin.init a:=by
  funext a i;unfold actualPalmDropHistory Fin.init;rw [Fin.succAbove_last]

theorem actualPalmDropHistorySnoc (n:ℕ) (k:Fin (n+2)) (a:Fin (n+2)→ActualPalmConfig) (b:ActualPalmConfig):
    actualPalmDropHistory (n+1) k.castSucc (Fin.snoc (α:=fun _=>ActualPalmConfig) a b)=
      Fin.snoc (α:=fun _=>ActualPalmConfig) (actualPalmDropHistory n k a) b:=by
  funext i
  induction i using Fin.lastCases with
  | last=>
    have hh:k.castSucc.succAbove (Fin.last (n+1))=Fin.last (n+2):=by
      rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k)]
      rfl
    unfold actualPalmDropHistory
    rw [hh,Fin.snoc_last,Fin.snoc_last]
  | cast j=>
    have H:k.castSucc.succAbove j.castSucc=(k.succAbove j).castSucc:=by
      by_cases h:j.castSucc<k
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by exact_mod_cast h),Fin.succAbove_of_castSucc_lt _ _ h]
      · rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast le_of_not_gt h),Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
        rfl
    unfold actualPalmDropHistory
    rw [H,Fin.snoc_castSucc,Fin.snoc_castSucc]

theorem actualPalmDropHistoryPreservesLast (n:ℕ) (k:Fin (n+1)) (a:Fin (n+2)→ActualPalmConfig):
    actualPalmDropHistory n k.castSucc a (Fin.last n)=a (Fin.last (n+1)):=by
  unfold actualPalmDropHistory
  have H:k.castSucc.succAbove (Fin.last n)=Fin.last (n+1):=by
    rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k)];rfl
  rw [H]

theorem actualPalmAppendLawDropEarlier (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+2)→ActualPalmConfig)) [IsProbabilityMeasure μ]
    (k:Fin (n+1)) (t:ℝ) (ht:0≤t):
    Measure.map (actualPalmDropHistory (n+1) k.castSucc.castSucc)
      (actualPalmAppendLaw ρ hρ hρ1 p hp (n+1) μ t ht)=
      actualPalmAppendLaw ρ hρ hρ1 p hp n (Measure.map (actualPalmDropHistory n k.castSucc) μ) t ht:=by
  let F:=actualPalmDropHistory n k.castSucc
  let K:=actualPalmMarkovKernel ρ hρ hρ1 p hp t ht
  let S':(Fin (n+1)→ActualPalmConfig)→ActualPalmConfig:=fun a=>a (Fin.last n)
  have hS':Measurable S':=measurable_pi_apply _
  have he:(fun a:Fin (n+2)→ActualPalmConfig=>a (Fin.last (n+1)))=S'∘F:=by
    funext a;exact (actualPalmDropHistoryPreservesLast n k a).symm
  have hK:K.comap (fun a:Fin (n+2)→ActualPalmConfig=>a (Fin.last (n+1))) (measurable_pi_apply _)=K.comap (S'∘F) (hS'.comp (actualPalmDropHistoryMeasurable n k.castSucc)):=by
    apply Kernel.ext;intro a;rw [Kernel.comap_apply,Kernel.comap_apply];exact congrArg K (congrFun he a)
  unfold actualPalmAppendLaw
  change Measure.map (actualPalmDropHistory (n+1) k.castSucc.castSucc) (Measure.map _ (μ.compProd (K.comap (fun a:Fin (n+2)→ActualPalmConfig=>a (Fin.last (n+1))) (measurable_pi_apply _))))=_
  rw [hK,Measure.map_map (actualPalmDropHistoryMeasurable (n+1) k.castSucc.castSucc) (actualPalmFinSnocMeasurable (n+2))]
  have hm:Measurable (fun q:(Fin (n+2)→ActualPalmConfig)×ActualPalmConfig=>(F q.1,q.2)):=((actualPalmDropHistoryMeasurable n k.castSucc).comp measurable_fst).prodMk measurable_snd
  rw [←actualMarkovHistoryProjection μ F (actualPalmDropHistoryMeasurable n k.castSucc) S' hS' K,
    Measure.map_map (actualPalmFinSnocMeasurable (n+1)) hm]
  congr 1
  funext q
  exact actualPalmDropHistorySnoc n k.castSucc q.1 q.2

theorem actualPalmAppendLawDropPenultimate (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→ActualPalmConfig)) [IsProbabilityMeasure μ]
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    Measure.map (actualPalmDropHistory (n+1) (Fin.last (n+1)).castSucc)
      (actualPalmAppendLaw ρ hρ hρ1 p hp (n+1) (actualPalmAppendLaw ρ hρ hρ1 p hp n μ t ht) u hu)=
      actualPalmAppendLaw ρ hρ hρ1 p hp n μ (t+u) (add_nonneg ht hu):=by
  let S:(Fin (n+1)→ActualPalmConfig)→ActualPalmConfig:=fun a=>a (Fin.last n)
  have hS:Measurable S:=measurable_pi_apply _
  let K:=actualPalmMarkovKernel ρ hρ hρ1 p hp t ht
  let L:=actualPalmMarkovKernel ρ hρ hρ1 p hp u hu
  let ν:=μ.compProd (K.comap S hS)
  haveI:IsProbabilityMeasure ν:=inferInstance
  let F:=fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2
  let H:((Fin (n+2)→ActualPalmConfig))→ActualPalmConfig:=fun a=>a (Fin.last (n+1))
  have hH:Measurable H:=measurable_pi_apply _
  have hF:Measurable F:=actualPalmFinSnocMeasurable (n+1)
  have he:H∘F=Prod.snd:=by funext q;change Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2 (Fin.last (n+1))=q.2;rw [Fin.snoc_last]
  unfold actualPalmAppendLaw
  change Measure.map (actualPalmDropHistory (n+1) (Fin.last (n+1)).castSucc)
    (Measure.map (fun q:(Fin (n+2)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)
      ((Measure.map F ν).compProd (L.comap H hH)))=_
  rw [←actualMarkovHistoryProjection ν F hF H hH L]
  have heK:L.comap (H∘F) (hH.comp hF)=L.comap Prod.snd measurable_snd:=by apply Kernel.ext;intro q;rw [Kernel.comap_apply,Kernel.comap_apply];exact congrArg L (congrFun he q)
  rw [heK]
  have hmap:Measurable (fun q:((Fin (n+1)→ActualPalmConfig)×ActualPalmConfig)×ActualPalmConfig=>(F q.1,q.2)):=(hF.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map (actualPalmFinSnocMeasurable (n+2)) hmap,
    Measure.map_map (actualPalmDropHistoryMeasurable (n+1) _) ((actualPalmFinSnocMeasurable (n+2)).comp hmap)]
  have hc:Measurable (fun q:((Fin (n+1)→ActualPalmConfig)×ActualPalmConfig)×ActualPalmConfig=>(q.1.1,q.2)):=(measurable_fst.comp measurable_fst).prodMk measurable_snd
  rw [←actualPalmTwoGridCollapse ρ hρ hρ1 p hp μ S hS t u ht hu,
    Measure.map_map (actualPalmFinSnocMeasurable (n+1)) hc]
  congr 1
  funext q
  change actualPalmDropHistory (n+1) (Fin.last (n+1)).castSucc (Fin.snoc (α:=fun _=>ActualPalmConfig) (F q.1) q.2)=Fin.snoc (α:=fun _=>ActualPalmConfig) q.1.1 q.2
  rw [actualPalmDropHistorySnoc,actualPalmDropHistoryLast]
  unfold F
  congr 1;exact Fin.init_snoc _ _

#print axioms actualPalmDropHistorySnoc
#print axioms actualPalmDropHistoryPreservesLast
#print axioms actualPalmAppendLawDropEarlier
#print axioms actualPalmAppendLawDropPenultimate
end
end ASEPTwoPin
