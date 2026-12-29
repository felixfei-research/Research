import ASEPFiniteRangeMarkedAppendProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

theorem asepFiniteRangeMarkedGridDeleteFirstOfTwo (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (τ:Fin 2→ℝ≥0) (hτ:Monotone τ):
    Measure.map (asepFiniteRangeMarkedDropHistory D 0 0) (asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 1 τ hτ)=
      asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 0 (τ∘(0:Fin 2).succAbove) (hτ.comp (Fin.succAboveOrderEmb _).monotone):=by
  let M:=asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp (τ 0) (τ 0).2
  let M':=asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp (τ ((0:Fin 2).succAbove 0)) (τ ((0:Fin 2).succAbove 0)).2
  let f:=fun η:(ASEPFiniteRangeMarkedState D)=>fun _:Fin 1=>η
  let μ:=Measure.map f M
  let S:=fun a:Fin 1→(ASEPFiniteRangeMarkedState D)=>a (Fin.last 0)
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_id
  have hS:Measurable S:=measurable_pi_apply _
  haveI:IsProbabilityMeasure M:=asepFiniteRangeMarkedInitialAtProbability D ρ hρ hρ1 p hp (τ 0) (τ 0).2
  haveI:IsProbabilityMeasure μ:=⟨by unfold μ;rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let t:ℝ:=(τ (Fin.last 1):ℝ)-(τ ((Fin.last 0).castSucc):ℝ)
  have ht:0≤t:=sub_nonneg.mpr (by exact_mod_cast hτ (Fin.le_last _))
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp t ht
  unfold asepFiniteRangeMarkedFiniteGridLaw asepFiniteRangeMarkedAppendLaw
  change Measure.map (asepFiniteRangeMarkedDropHistory D 0 0) (Measure.map (fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) (μ.compProd (K.comap S hS)))=Measure.map f M'
  rw [Measure.map_map (asepFiniteRangeMarkedDropHistoryMeasurable D 0 0) (asepFiniteRangeMarkedFinSnocMeasurable D 1)]
  have he:asepFiniteRangeMarkedDropHistory D 0 0 ∘ (fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2)=f∘Prod.snd:=by
    funext q i
    have hi:i=Fin.last 0:=by apply Fin.ext;have h:=i.2;change i.val=0;omega
    subst i
    change Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2 ((0:Fin 2).succAbove (Fin.last 0))=q.2
    rw [Fin.zero_succAbove];exact Fin.snoc_last _ _
  rw [he,←Measure.map_map hf measurable_snd,actualMarkovHistoryForget μ S hS K]
  have hSM:Measure.map S μ=M:=by unfold μ;rw [Measure.map_map hS hf];exact Measure.map_id
  rw [hSM]
  have Hadv:M.bind K=M':=by
    unfold M K M'
    change (asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp (τ 0) (τ 0).2).bind (asepFiniteRangeMarkedTransitionMeasure D p hp t ht)=_
    rw [asepFiniteRangeMarkedInitialAtAdvance]
    congr 1
    unfold t
    rw [Fin.zero_succAbove]
    change (τ 0:ℝ)+((τ (Fin.last 1):ℝ)-(τ 0:ℝ))=(τ (Fin.last 1):ℝ)
    ring
  rw [Hadv]

theorem asepFiniteRangeMarkedGridDelete (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ≥0) (hτ:Monotone τ) (k:Fin (n+2)):
    Measure.map (asepFiniteRangeMarkedDropHistory D n k) (asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp (n+1) τ hτ)=
      asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n (τ∘k.succAbove) (hτ.comp (Fin.succAboveOrderEmb k).monotone):=by
  induction n with
  | zero=>
    by_cases h:k=0
    · subst k; exact asepFiniteRangeMarkedGridDeleteFirstOfTwo D ρ hρ hρ1 p hp τ hτ
    · have H:k=Fin.last 1:=by apply Fin.ext;have hk:=k.2;have h0:k.1≠0:=fun he=>h (Fin.ext he);change k.val=1;omega
      subst k
      rw [asepFiniteRangeMarkedDropHistoryLast,asepFiniteRangeMarkedFiniteGridPrefix]
      congr 1
      funext i;rw [Fin.succAbove_last];rfl
  | succ n ih=>
    induction k using Fin.lastCases with
    | last=>
      rw [asepFiniteRangeMarkedDropHistoryLast,asepFiniteRangeMarkedFiniteGridPrefix]
      congr 1
      funext i;rw [Fin.succAbove_last];rfl
    | cast k=>
      induction k using Fin.lastCases with
      | last=>
        let τ0:=Fin.init (Fin.init τ)
        have hτ0:Monotone τ0:=fun i j h=>hτ h
        let μ:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ0 hτ0
        haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n τ0 hτ0
        let t:ℝ:=(τ ((Fin.last (n+1)).castSucc):ℝ)-(τ ((Fin.last n).castSucc.castSucc):ℝ)
        let u:ℝ:=(τ (Fin.last (n+2)):ℝ)-(τ ((Fin.last (n+1)).castSucc):ℝ)
        have ht:0≤t:=sub_nonneg.mpr (by exact_mod_cast hτ (by exact_mod_cast Fin.le_last (Fin.last n).castSucc))
        have hu:0≤u:=sub_nonneg.mpr (by exact_mod_cast hτ (Fin.le_last _))
        have he:asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp (n+2) τ hτ=
            asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp (n+1) (asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp n μ t ht) u hu:=rfl
        rw [he,asepFiniteRangeMarkedAppendLawDropPenultimate]
        let κ:Fin (n+3):=(Fin.last (n+1)).castSucc
        let τ':Fin (n+2)→ℝ≥0:=τ∘κ.succAbove
        have hτ':Monotone τ':=hτ.comp (Fin.succAboveOrderEmb κ).monotone
        have hprefix:Fin.init τ'=τ0:=by
          funext i
          change τ (κ.succAbove i.castSucc)=τ i.castSucc.castSucc
          rw [Fin.succAbove_of_castSucc_lt _ _ (by unfold κ;change i.val<n+1;exact i.2)]
        have hlast:τ' (Fin.last (n+1))=τ (Fin.last (n+2)):=by
          unfold τ' Function.comp
          rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _)];rfl
        have hprev:τ' ((Fin.last n).castSucc)=τ ((Fin.last n).castSucc.castSucc):=by
          unfold τ' Function.comp
          rw [Fin.succAbove_of_castSucc_lt _ _ (by exact_mod_cast Fin.castSucc_lt_last (Fin.last n))]
        have hd:t+u=(τ' (Fin.last (n+1)):ℝ)-(τ' ((Fin.last n).castSucc):ℝ):=by unfold t u;rw [hlast,hprev];ring
        change _=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp (n+1) τ' hτ'
        rw [asepFiniteRangeMarkedFiniteGridLaw]
        have H:asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n (Fin.init τ') (fun i j h=>hτ' h)=μ:=by
          unfold μ;congr
        rw [H]
        congr
      | cast k=>
        let τp:=Fin.init τ
        have hτp:Monotone τp:=fun i j h=>hτ h
        let μ:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp (n+1) τp hτp
        haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp _ _ _
        let u:ℝ:=(τ (Fin.last (n+2)):ℝ)-(τ ((Fin.last (n+1)).castSucc):ℝ)
        have hu:0≤u:=sub_nonneg.mpr (by exact_mod_cast hτ (Fin.le_last _))
        have he:asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp (n+2) τ hτ=asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp (n+1) μ u hu:=rfl
        rw [he,asepFiniteRangeMarkedAppendLawDropEarlier]
        have Hip:=ih τp hτp k.castSucc
        change Measure.map (asepFiniteRangeMarkedDropHistory D n k.castSucc) μ=_ at Hip
        rw [Hip]
        let κ:Fin (n+3):=k.castSucc.castSucc
        let τ':Fin (n+2)→ℝ≥0:=τ∘κ.succAbove
        have hτ':Monotone τ':=hτ.comp (Fin.succAboveOrderEmb κ).monotone
        have hprefix:Fin.init τ'=τp∘k.castSucc.succAbove:=by
          funext i
          change τ (κ.succAbove i.castSucc)=τ ((k.castSucc.succAbove i).castSucc)
          congr 1
          by_cases h:i.castSucc<k.castSucc
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by unfold κ;exact_mod_cast h),Fin.succAbove_of_castSucc_lt _ _ h]
          · rw [Fin.succAbove_of_le_castSucc _ _ (by unfold κ;exact_mod_cast le_of_not_gt h),Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
            rfl
        have hlast:τ' (Fin.last (n+1))=τ (Fin.last (n+2)):=by unfold τ' Function.comp;rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k.castSucc)];rfl
        have hprev:τ' ((Fin.last n).castSucc)=τ ((Fin.last (n+1)).castSucc):=by
          unfold τ' Function.comp
          rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k)];rfl
        have hd:u=(τ' (Fin.last (n+1)):ℝ)-(τ' ((Fin.last n).castSucc):ℝ):=by unfold u;rw [hlast,hprev]
        change _=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp (n+1) τ' hτ'
        rw [asepFiniteRangeMarkedFiniteGridLaw]
        have H:asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n (Fin.init τ') (fun i j h=>hτ' h)=
          asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n (τp∘k.castSucc.succAbove) (hτp.comp (Fin.succAboveOrderEmb k.castSucc).monotone):=by congr
        rw [H]
        congr

#print axioms asepFiniteRangeMarkedGridDeleteFirstOfTwo
#print axioms asepFiniteRangeMarkedGridDelete
end
end ASEPTwoPin
