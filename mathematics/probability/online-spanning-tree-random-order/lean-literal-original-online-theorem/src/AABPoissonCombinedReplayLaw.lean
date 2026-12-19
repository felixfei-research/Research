import AABPoissonActualLateBoundary
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1500000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem repairChronoReplay_fixedLength_measurable {n : ℕ} (c : CheapPhysicalOffer n→ℝ)
    (hc : Measurable c) (k : ℕ) :
    Measurable (fun p : SimpleGraph (Fin n) × (Fin k→CheapPhysicalOffer n) =>
      repairChronoReplay c p.1 (List.ofFn p.2)) := by
  induction k with
  | zero => simpa [repairChronoReplay] using
      (measurable_fst.prodMk measurable_const :
        Measurable (fun p : SimpleGraph (Fin n) × (Fin 0→CheapPhysicalOffer n) => (p.1,(0:ℝ))))
  | succ k ih =>
    let X := SimpleGraph (Fin n) × (Fin (k+1)→CheapPhysicalOffer n)
    let z (p : X) := p.2 0
    let L (p : X) := fun i : Fin k => p.2 i.succ
    have hz : Measurable z := (measurable_pi_apply 0).comp measurable_snd
    have hL : Measurable L := measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd
    let Q (p : X) := (p.1,(z p).2.1)
    have hQ : Measurable Q := measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).comp hz)
    have H : MeasurableSet {p : X | repairOfferEligible p.1 (z p)} :=
      (Set.toFinite {q : SimpleGraph (Fin n) × CompleteEdge n |
        ¬q.1.Reachable q.2.val.1 q.2.val.2}).measurableSet.preimage hQ
    have hg : Measurable (fun p : X => repairOfferMerge p.1 (z p)) :=
      (measurable_of_finite (fun q : SimpleGraph (Fin n) × CompleteEdge n =>
        q.1 ⊔ singletonEdge q.2.val.1 q.2.val.2)).comp hQ
    let R (p : X) := repairChronoReplay c (repairOfferMerge p.1 (z p)) (List.ofFn (L p))
    have hR : Measurable R := ih.comp (hg.prodMk hL)
    have hyes : Measurable (fun p : X => ((R p).1,c (z p)+(R p).2)) :=
      (measurable_fst.comp hR).prodMk ((hc.comp hz).add (measurable_snd.comp hR))
    have hno := ih.comp (measurable_fst.prodMk hL)
    simpa only [List.ofFn_succ,repairChronoReplay,z,L,R,Set.piecewise] using hyes.piecewise H hno

def normalizedHorizonOutcome {n : ℕ} (η : ℝ)
    (p : SimpleGraph (Fin n) × PoissonRectangleSample (CheapPhysicalOffer n)) :
    SimpleGraph (Fin n) × ℝ :=
  let q := repairChronoReplay (repairNormalizedPrice n) p.1 (List.ofFn p.2.2)
  (q.1,q.2/η)

theorem normalizedHorizonOutcome_measurable {n : ℕ} (η : ℝ) :
    Measurable (normalizedHorizonOutcome (n:=n) η) := by
  let X := PoissonRectangleSample (CheapPhysicalOffer n)
  let k (p : SimpleGraph (Fin n) × X) := p.2.1
  have hk : Measurable k := by
    apply Measurable.comp _ measurable_snd
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro m
    change MeasurableSet ((fun _ : Fin m→CheapPhysicalOffer n => m) ⁻¹' S)
    exact measurable_const hS
  have hP : Measurable (repairNormalizedPrice n) :=
    (Real.continuous_exp.measurable.comp measurable_fst).mul
      (measurable_const.mul (measurable_snd.comp measurable_snd))
  have hF (m : ℕ) : Measurable (fun q : SimpleGraph (Fin n) × (Fin m→CheapPhysicalOffer n) =>
      normalizedHorizonOutcome η (q.1,⟨m,q.2⟩)) := by
    have H := repairChronoReplay_fixedLength_measurable _ hP m
    exact (measurable_fst.comp H).prodMk ((measurable_snd.comp H).div_const η)
  let E (m : ℕ) (v : Fin m→CheapPhysicalOffer n) : X := ⟨m,v⟩
  have hE (m : ℕ) : MeasurableEmbedding (E m) := by
    refine ⟨fun _ _ h => by cases h; rfl,poissonRectangleSigma_inclusion_measurable m,?_⟩
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet ((E j) ⁻¹' (E m '' S))
    by_cases hj : j=m
    · subst j
      exact (Set.preimage_image_eq _ (show Injective (E m) from fun _ _ h => by cases h; rfl)).symm ▸ hS
    · have F : E j ⁻¹' (E m '' S) = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false,Set.mem_preimage,Set.mem_image,iff_false]
        rintro ⟨y,hy,e⟩
        exact hj ((congrArg Sigma.fst e).symm)
      rw [F]
      exact MeasurableSet.empty
  have hEmb (m : ℕ) : MeasurableEmbedding (Prod.map (id : SimpleGraph (Fin n)→SimpleGraph (Fin n)) (E m)) :=
    MeasurableEmbedding.id.prodMap (hE m)
  obtain ⟨f,hf,hEq⟩ : ∃ f : ℕ → SimpleGraph (Fin n) × X → (SimpleGraph (Fin n) × ℝ),
      (∀ m,Measurable (f m)) ∧
      (∀ m, f m ∘ Prod.map (id : SimpleGraph (Fin n)→SimpleGraph (Fin n)) (E m) =
        fun p => normalizedHorizonOutcome η (p.1,⟨m,p.2⟩)) := by
    choose f hf hEq using fun m => (hEmb m).exists_measurable_extend (hF m) (fun _ => ⟨(⊥,0)⟩)
    exact ⟨f,hf,hEq⟩
  have H := poisson_measurable_finite_choice k
    (fun m => (measurableSet_singleton m).preimage hk) f hf
  convert H using 1
  funext p
  rcases p with ⟨G,⟨m,v⟩⟩
  exact (congrFun (hEq m) (G,v)).symm
theorem physical_combined_replay_finite_outcome_law {n : ℕ} (hn : 2≤n)
    {η : ℝ} (hη : 0<η) (hη1 : η<1) (T : ℕ) (hT : 0<T)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)) (hd : Measurable D)
    (G : (PoissonHistoryQuery n→ℕ) → SimpleGraph (Fin n)) (hG : Measurable G) :
    letI : IsProbabilityMeasure ((allOfferedRepairMarks n).map Prod.snd) := by
      rw [actual_repair_raw_mark_projection]
      letI : Nonempty (CompleteEdge n) := Fintype.card_pos_iff.mp (completeEdge_card_pos hn)
      exact repairWindow_mark_probability _ Finset.univ_nonempty
    let P := unboundedPoissonTapeLaw n hn
    let ν := ((rawGapTapeLaw (allRawRepairRate n) (allRawRepairRate_pos hn)).prod
          (Measure.infinitePi fun _ : ℕ => (allOfferedRepairMarks n).map Prod.snd)).map
          (D ∘ tapeCountCode code ∘ rawHorizonReadout T)
    P.map (fun p => normalizedHorizonOutcome η
      (G (poissonStrictPastCounts (1-η) p),D (physicalRepairCausalCounts η code hc
        (physicalLateTime η T) (poissonStrictPastCounts (physicalLateTime η T) p)))) =
    (((P.map (poissonStrictPastCounts (1-η))).map G).prod ν).map (normalizedHorizonOutcome η) := by
  dsimp only
  let P := unboundedPoissonTapeLaw n hn
  let k := repairPastCap n (physicalLateTime η T)
  let X := PoissonRectangleSample (CheapPhysicalOffer n)
  let H := poissonStrictPastCounts (n:=n) (1-η)
  let C := physicalRepairCountCode (Finset.univ : Finset (CompleteEdge n)) η T k code
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  have hν := physical_decoded_horizon_matches_canonical_fixed hn (T:=(T:ℝ)) hη hη1.le (by exact_mod_cast hT) hc D hd
  have hH : Measurable H := poissonStrictPastCounts_measurable _
  have hC : Measurable C := physicalRepairCountCode_measurable _ _ _ _ hc
  have hI := unbounded_poisson_fixed_cut_configurations hn (t:=1-η) (by linarith) (by linarith)
  have hInd : IndepFun H (D ∘ C) P := by
    have J := hI.comp measurable_id (hd.comp (lateRepairCountFromHistory_measurable η T k hc))
    have E : (D ∘ lateRepairCountFromHistory η T k code hc) ∘ poissonTimeSplitCounts (1-η) 1 = D ∘ C :=
      funext fun p => congrArg D (lateRepairCountFromHistory_exact hη k hc p)
    rwa [E] at J
  have hJ := (indepFun_iff_map_prod_eq_prod_map_map
    (hG.comp hH).aemeasurable (hd.comp hC).aemeasurable).mp (hInd.comp hG measurable_id)
  change P.map (fun p => (G (H p),D (C p))) =
    (P.map (G ∘ H)).prod (P.map (D ∘ C)) at hJ
  rw [← Measure.map_map hG hH,hν] at hJ
  have HE := congrArg (fun Q : Measure (SimpleGraph (Fin n) × X) =>
    Q.map (normalizedHorizonOutcome η)) hJ
  dsimp only at HE
  have HH : Measurable (fun p => (G (H p),D (C p))) :=
    (hG.comp hH).prodMk (hd.comp hC)
  rw [Measure.map_map (normalizedHorizonOutcome_measurable η) HH] at HE
  refine (Measure.map_congr ?_).trans HE
  filter_upwards [physicalRepair_native_count_eq_horizon hn hη hc] with p hp
  change normalizedHorizonOutcome η (G (H p),D _) = normalizedHorizonOutcome η (G (H p),D (C p))
  rw [← hp T]

#print axioms physical_combined_replay_finite_outcome_law
#print axioms normalizedHorizonOutcome_measurable
end AABFluid
