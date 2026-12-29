import ASEPActualPalmAppendLawProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

theorem actualPalmGridDeleteFirstOfTwo (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (τ:Fin 2→ℝ) (hτ:Monotone τ):
    Measure.map (actualPalmDropHistory 0 0) (actualPalmFiniteGridLaw ρ hρ hρ1 p hp 1 τ hτ)=
      actualPalmFiniteGridLaw ρ hρ hρ1 p hp 0 (τ∘(0:Fin 2).succAbove) (hτ.comp (Fin.succAboveOrderEmb _).monotone):=by
  let M:=actualPalmBernoulliMeasure ρ hρ hρ1
  let f:=fun η:ActualPalmConfig=>fun _:Fin 1=>η
  let μ:=Measure.map f M
  let S:=fun a:Fin 1→ActualPalmConfig=>a (Fin.last 0)
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_id
  have hS:Measurable S:=measurable_pi_apply _
  haveI:IsProbabilityMeasure M:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=⟨by unfold μ;rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let t:=τ (Fin.last 1)-τ ((Fin.last 0).castSucc)
  have ht:0≤t:=sub_nonneg.mpr (hτ (Fin.le_last _))
  let K:=actualPalmMarkovKernel ρ hρ hρ1 p hp t ht
  unfold actualPalmFiniteGridLaw actualPalmAppendLaw
  change Measure.map (actualPalmDropHistory 0 0) (Measure.map (fun q:(Fin 1→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2) (μ.compProd (K.comap S hS)))=μ
  rw [Measure.map_map (actualPalmDropHistoryMeasurable 0 0) (actualPalmFinSnocMeasurable 1)]
  have he:actualPalmDropHistory 0 0 ∘ (fun q:(Fin 1→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)=f∘Prod.snd:=by
    funext q i
    have hi:i=Fin.last 0:=by apply Fin.ext;have h:=i.2;change i.val=0;omega
    subst i
    change Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2 ((0:Fin 2).succAbove (Fin.last 0))=q.2
    rw [Fin.zero_succAbove];exact Fin.snoc_last _ _
  rw [he,←Measure.map_map hf measurable_snd,actualMarkovHistoryForget μ S hS K]
  have hSM:Measure.map S μ=M:=by unfold μ;rw [Measure.map_map hS hf];exact Measure.map_id
  rw [hSM,show M.bind K=M from actualPalmTransitionStationaryBernoulli ρ hρ hρ1 p hp t ht]

theorem actualPalmGridDelete (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ) (k:Fin (n+2)):
    Measure.map (actualPalmDropHistory n k) (actualPalmFiniteGridLaw ρ hρ hρ1 p hp (n+1) τ hτ)=
      actualPalmFiniteGridLaw ρ hρ hρ1 p hp n (τ∘k.succAbove) (hτ.comp (Fin.succAboveOrderEmb k).monotone):=by
  induction n with
  | zero=>
    by_cases h:k=0
    · subst k; exact actualPalmGridDeleteFirstOfTwo ρ hρ hρ1 p hp τ hτ
    · have H:k=Fin.last 1:=by apply Fin.ext;have hk:=k.2;have h0:k.1≠0:=fun he=>h (Fin.ext he);change k.val=1;omega
      subst k
      rw [actualPalmDropHistoryLast,actualPalmFiniteGridPrefix]
      congr 1
      funext i;rw [Fin.succAbove_last];rfl
  | succ n ih=>
    induction k using Fin.lastCases with
    | last=>
      rw [actualPalmDropHistoryLast,actualPalmFiniteGridPrefix]
      congr 1
      funext i;rw [Fin.succAbove_last];rfl
    | cast k=>
      induction k using Fin.lastCases with
      | last=>
        let τ0:=Fin.init (Fin.init τ)
        have hτ0:Monotone τ0:=fun i j h=>hτ h
        let μ:=actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ0 hτ0
        haveI:IsProbabilityMeasure μ:=actualPalmFiniteGridProbability ρ hρ hρ1 p hp n τ0 hτ0
        let t:=τ ((Fin.last (n+1)).castSucc)-τ ((Fin.last n).castSucc.castSucc)
        let u:=τ (Fin.last (n+2))-τ ((Fin.last (n+1)).castSucc)
        have ht:0≤t:=sub_nonneg.mpr (hτ (by exact_mod_cast Fin.le_last (Fin.last n).castSucc))
        have hu:0≤u:=sub_nonneg.mpr (hτ (Fin.le_last _))
        have he:actualPalmFiniteGridLaw ρ hρ hρ1 p hp (n+2) τ hτ=
            actualPalmAppendLaw ρ hρ hρ1 p hp (n+1) (actualPalmAppendLaw ρ hρ hρ1 p hp n μ t ht) u hu:=rfl
        rw [he,actualPalmAppendLawDropPenultimate]
        let κ:Fin (n+3):=(Fin.last (n+1)).castSucc
        let τ':Fin (n+2)→ℝ:=τ∘κ.succAbove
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
        have hd:t+u=τ' (Fin.last (n+1))-τ' ((Fin.last n).castSucc):=by unfold t u;rw [hlast,hprev];ring
        change _=actualPalmFiniteGridLaw ρ hρ hρ1 p hp (n+1) τ' hτ'
        rw [actualPalmFiniteGridLaw]
        have H:actualPalmFiniteGridLaw ρ hρ hρ1 p hp n (Fin.init τ') (fun i j h=>hτ' h)=μ:=by
          unfold μ;congr
        rw [H]
        congr
      | cast k=>
        let τp:=Fin.init τ
        have hτp:Monotone τp:=fun i j h=>hτ h
        let μ:=actualPalmFiniteGridLaw ρ hρ hρ1 p hp (n+1) τp hτp
        haveI:IsProbabilityMeasure μ:=actualPalmFiniteGridProbability ρ hρ hρ1 p hp _ _ _
        let u:=τ (Fin.last (n+2))-τ ((Fin.last (n+1)).castSucc)
        have hu:0≤u:=sub_nonneg.mpr (hτ (Fin.le_last _))
        have he:actualPalmFiniteGridLaw ρ hρ hρ1 p hp (n+2) τ hτ=actualPalmAppendLaw ρ hρ hρ1 p hp (n+1) μ u hu:=rfl
        rw [he,actualPalmAppendLawDropEarlier]
        have Hip:=ih τp hτp k.castSucc
        change Measure.map (actualPalmDropHistory n k.castSucc) μ=_ at Hip
        rw [Hip]
        let κ:Fin (n+3):=k.castSucc.castSucc
        let τ':Fin (n+2)→ℝ:=τ∘κ.succAbove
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
        have hd:u=τ' (Fin.last (n+1))-τ' ((Fin.last n).castSucc):=by unfold u;rw [hlast,hprev]
        change _=actualPalmFiniteGridLaw ρ hρ hρ1 p hp (n+1) τ' hτ'
        rw [actualPalmFiniteGridLaw]
        have H:actualPalmFiniteGridLaw ρ hρ hρ1 p hp n (Fin.init τ') (fun i j h=>hτ' h)=
          actualPalmFiniteGridLaw ρ hρ hρ1 p hp n (τp∘k.castSucc.succAbove) (hτp.comp (Fin.succAboveOrderEmb k.castSucc).monotone):=by congr
        rw [H]
        congr

#print axioms actualPalmGridDeleteFirstOfTwo
#print axioms actualPalmGridDelete
end
end ASEPTwoPin
