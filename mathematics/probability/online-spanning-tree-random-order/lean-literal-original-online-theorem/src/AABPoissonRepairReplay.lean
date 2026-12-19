import AABPoissonCountReconstruct
import AABPoissonCompletionPhysical
open MeasureTheory ProbabilityTheory Set Function Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

def repairOfferEdge {n : ℕ} (z : CheapPhysicalOffer n) : CompleteEdge n := z.2.1

def repairOfferEligible {n : ℕ} (G : SimpleGraph (Fin n)) (z : CheapPhysicalOffer n) : Prop :=
  ¬G.Reachable (repairOfferEdge z).val.1 (repairOfferEdge z).val.2

def repairOfferMerge {n : ℕ} (G : SimpleGraph (Fin n)) (z : CheapPhysicalOffer n) :
    SimpleGraph (Fin n) :=
  G ⊔ singletonEdge (repairOfferEdge z).val.1 (repairOfferEdge z).val.2

def repairNormalizedPrice (n : ℕ) (z : CheapPhysicalOffer n) : ℝ :=
  Real.exp z.1 * ((4/(n:ℝ))*z.2.2)

def repairPhysicalToLog (n : ℕ) (η : ℝ) (z : CheapPhysicalOffer n) : CheapPhysicalOffer n :=
  clockFirstPhysicalLog n η z

theorem repairNormalizedPrice_true_physical {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η)
    {z : CheapPhysicalOffer n} (ht : z.1<1) :
    repairNormalizedPrice n (repairPhysicalToLog n η z) / η = z.2.2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have H : 0 < η/(1-z.1) := div_pos hη (sub_pos.mpr ht)
  unfold repairNormalizedPrice repairPhysicalToLog clockFirstPhysicalLog
    poissonCompletionClockMap completionThreshold
  simp only [Real.exp_log H]
  field_simp [hη.ne',hn'.ne',(sub_pos.mpr ht).ne']
  <;> ring

def repairChronoReplay {n : ℕ} (price : CheapPhysicalOffer n → ℝ) :
    SimpleGraph (Fin n) → List (CheapPhysicalOffer n) → SimpleGraph (Fin n) × ℝ
  | G, [] => (G,0)
  | G,z::zs =>
    if repairOfferEligible G z then
      let p := repairChronoReplay price (repairOfferMerge G z) zs
      (p.1,price z+p.2)
    else repairChronoReplay price G zs

def repairFirstCross {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (CheapPhysicalOffer n) → Option (CheapPhysicalOffer n × List (CheapPhysicalOffer n))
  | [] => none
  | z::zs => if repairOfferEligible G z then some (z,zs) else repairFirstCross G zs

theorem repairFirstCross_exact_replay {n : ℕ} (price : CheapPhysicalOffer n→ℝ)
    (G : SimpleGraph (Fin n)) (zs : List (CheapPhysicalOffer n))
    (z : CheapPhysicalOffer n) (tail : List (CheapPhysicalOffer n))
    (h : repairFirstCross G zs = some (z,tail)) :
    repairOfferEligible G z ∧
      repairChronoReplay price G zs =
        ((repairChronoReplay price (repairOfferMerge G z) tail).1,
          price z+(repairChronoReplay price (repairOfferMerge G z) tail).2) := by
  induction zs with
  | nil => simp [repairFirstCross] at h
  | cons w ws ih =>
    by_cases hw : repairOfferEligible G w
    · simp [repairFirstCross,hw] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨hw,by simp [repairChronoReplay,hw]⟩
    · simp [repairFirstCross,hw] at h
      have H := ih h
      exact ⟨H.1,by simpa [repairChronoReplay,hw] using H.2⟩

theorem repairChronoReplay_log_exact {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η)
    (G : SimpleGraph (Fin n)) (zs : List (CheapPhysicalOffer n))
    (h : ∀ z∈zs,z.1<1) :
    let a := repairChronoReplay (fun z : CheapPhysicalOffer n => z.2.2) G zs
    let b := repairChronoReplay (repairNormalizedPrice n) G (zs.map (repairPhysicalToLog n η))
    a.1 = b.1 ∧ a.2 = b.2 / η := by
  induction zs generalizing G with
  | nil => simp [repairChronoReplay]
  | cons z zs ih =>
    have hz : z.1<1 := h z (List.mem_cons_self ..)
    have ht (w) (hw : w∈zs) := h w (List.mem_cons_of_mem _ hw)
    have hm : repairOfferMerge G (repairPhysicalToLog n η z) = repairOfferMerge G z := rfl
    have he : repairOfferEligible G (repairPhysicalToLog n η z) = repairOfferEligible G z := rfl
    by_cases H : repairOfferEligible G z
    · have H0 := ih (repairOfferMerge G z) ht
      simp only [List.map_cons,repairChronoReplay,he,H,if_pos,hm]
      refine ⟨H0.1,?_⟩
      rw [H0.2,add_div,repairNormalizedPrice_true_physical hn hη hz]
    · simpa only [List.map_cons,repairChronoReplay,he,H,if_neg] using ih G ht

theorem repairChronoReplay_forest_components {n : ℕ}
    (price : CheapPhysicalOffer n→ℝ)
    (G : SimpleGraph (Fin n)) (zs : List (CheapPhysicalOffer n))
    (hf : G.IsAcyclic) :
    (repairChronoReplay price G zs).1.IsAcyclic ∧
      components (repairChronoReplay price G zs).1 ≤ components G := by
  induction zs generalizing G with
  | nil => exact ⟨hf,le_rfl⟩
  | cons z zs ih =>
    by_cases h : repairOfferEligible G z
    · have hF : (repairOfferMerge G z).IsAcyclic := single_intercomponent_forest hf h
      have H := ih (repairOfferMerge G z) hF
      have hc := components_crossMerge_exact G (⟨repairOfferEdge z,h⟩ : CrossEdge G)
      change components (repairOfferMerge G z) + 1 = components G at hc
      simpa only [repairChronoReplay,if_pos h] using
        (show (repairChronoReplay price (repairOfferMerge G z) zs).1.IsAcyclic ∧
          components (repairChronoReplay price (repairOfferMerge G z) zs).1 ≤ components G from
          ⟨H.1,H.2.trans (by omega)⟩)
    · simpa only [repairChronoReplay,if_neg h] using ih G hf

def repairFirstEligibleAt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (p : ℕ→CheapPhysicalOffer n) : Prop :=
  repairOfferEligible G (p k) ∧ ∀ j<k,¬repairOfferEligible G (p j)

theorem repairFirstEligibleAt_prefix {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    MeasurableSet[MeasurableSpace.comap (arrivalPrefix (X:=CheapPhysicalOffer n) (k+1)) inferInstance]
      {p | repairFirstEligibleAt G k p} := by
  let E : Set (CheapPhysicalOffer n) := {z | repairOfferEligible G z}
  have hE : MeasurableSet E :=
    (MeasurableSpace.measurableSet_top (s:={e : CompleteEdge n | ¬G.Reachable e.val.1 e.val.2})).preimage
      (measurable_fst.comp measurable_snd)
  let T : Set (Fin (k+1)→CheapPhysicalOffer n) :=
    (fun p => p (Fin.last k)) ⁻¹' E ∩
      ⋂ j : Fin k, (fun p => p j.castSucc) ⁻¹' Eᶜ
  have hT : MeasurableSet T := (hE.preimage (measurable_pi_apply (Fin.last k))).inter
    (MeasurableSet.iInter fun j : Fin k => hE.compl.preimage (measurable_pi_apply j.castSucc))
  refine ⟨T,hT,?_⟩
  ext p
  change (repairOfferEligible G (p k) ∧
    (arrivalPrefix (k+1) p) ∈ ⋂ j : Fin k, (fun x : Fin (k+1)→CheapPhysicalOffer n => x j.castSucc) ⁻¹' Eᶜ) ↔ _
  simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_compl_iff,arrivalPrefix,E,Set.mem_setOf_eq,
    repairFirstEligibleAt]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨ha,fun j hj => hb ⟨j,hj⟩⟩
  · rintro ⟨ha,hb⟩
    exact ⟨ha,fun j => hb j.val j.isLt⟩

/-- The first currently eligible edge uses the processed prefix only, so on
that event the unexamined arrival tail has the original iid marked law. -/
theorem repair_first_eligible_fresh_raw_tail {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ]
    (A : Set (ℕ→CheapPhysicalOffer n))
    (hA : MeasurableSet[MeasurableSpace.comap
      (arrivalPrefix (X:=CheapPhysicalOffer n) (k+1)) inferInstance] A)
    (Q : Set (ℕ→CheapPhysicalOffer n)) (hQ : MeasurableSet Q) :
    let μ := Measure.infinitePi fun _ : ℕ => ρ
    μ ((A ∩ {p | repairFirstEligibleAt G k p}) ∩ arrivalSuffix (k+1) ⁻¹' Q) =
      μ (A ∩ {p | repairFirstEligibleAt G k p}) * μ Q := by
  intro μ
  have H := (Indep_iff _ _ _).mp (iid_arrivalPrefix_indep_suffix ρ (k+1))
    (A ∩ {p | repairFirstEligibleAt G k p}) (arrivalSuffix (k+1) ⁻¹' Q)
    (hA.inter (repairFirstEligibleAt_prefix G k)) ⟨Q,hQ,rfl⟩
  rw [← Measure.map_apply (arrivalSuffix_measurable (k+1)) hQ, iid_arrivalSuffix_law] at H
  exact H

theorem repair_first_eligible_exists_ae {n : ℕ} (G : SimpleGraph (Fin n))
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ]
    (hp : 0<ρ {z | repairOfferEligible G z}) :
    ∀ᵐ p ∂Measure.infinitePi (fun _ : ℕ => ρ), ∃ k, repairFirstEligibleAt G k p := by
  let E : Set (CheapPhysicalOffer n) := {z | repairOfferEligible G z}
  let μ := Measure.infinitePi fun _ : ℕ => ρ
  have hE : MeasurableSet E :=
    (MeasurableSpace.measurableSet_top (s:={e : CompleteEdge n | ¬G.Reachable e.val.1 e.val.2})).preimage
      (measurable_fst.comp measurable_snd)
  have hq : ρ Eᶜ < 1 := by
    rw [measure_compl hE (measure_ne_top _ _),measure_univ]
    exact ENNReal.sub_lt_self (by norm_num) (by norm_num) hp.ne'
  have hNull : μ {p | ∀ j, p j∉E} = 0 := by
    apply le_antisymm _ (zero_le _)
    apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    apply Filter.Eventually.of_forall
    intro m
    have hS : μ ((Finset.range m : Set ℕ).pi fun _ => Eᶜ) = (ρ Eᶜ)^m := by
      rw [Measure.infinitePi_pi _ (fun _ _ => hE.compl)]
      simp
    rw [← hS]
    exact measure_mono fun _ h _ _ => h _
  have H : ∀ᵐ p ∂μ, ∃ k, p k∈E := by
    apply ae_iff.mpr
    simpa only [not_exists] using hNull
  exact H.mono fun p h =>
    ⟨Nat.find h,Nat.find_spec h,fun j hj => Nat.find_min h hj⟩

#print axioms repair_first_eligible_exists_ae
#print axioms repair_first_eligible_fresh_raw_tail
#print axioms repairFirstCross_exact_replay
#print axioms repairChronoReplay_log_exact
#print axioms repairChronoReplay_forest_components
end AABFluid
