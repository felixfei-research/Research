import AABPoissonPhysicalRawHorizon
import Mathlib.Data.List.OfFn
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 950000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

def rawAbsoluteRepairOffer {n : ℕ} (p : RawRepairTape n) (i : ℕ) : CheapPhysicalOffer n :=
  (cumulativeRawPrefix (fun j => (p j).1) (i+1), (p i).2.2)

def rawAbsoluteRepairList {n : ℕ} (p : RawRepairTape n) (m : ℕ) : List (CheapPhysicalOffer n) :=
  List.ofFn fun i : Fin m => rawAbsoluteRepairOffer p i.val

def stoppedRepairConsumed {n : ℕ} : ℕ → SimpleGraph (Fin n) → RawRepairTape n → ℕ
  | 0,_,_ => 0
  | b+1,G,p => firstEligibleIndex G p+1 + stoppedRepairConsumed b
    (repairMergeByEdge G (repairAcceptedRawMark G p).2.1) (repairSelectedTail G p)

def stoppedRepairSuccessful {n : ℕ} : ℕ → SimpleGraph (Fin n) → RawRepairTape n → Prop
  | 0,G,_ => G.Connected
  | b+1,G,p => firstEligibleExists G p ∧ stoppedRepairSuccessful b
    (repairMergeByEdge G (repairAcceptedRawMark G p).2.1) (repairSelectedTail G p)

theorem rawAbsoluteRepairList_add {n : ℕ} (p : RawRepairTape n) (m q : ℕ) :
    rawAbsoluteRepairList p (m+q) = rawAbsoluteRepairList p m ++
      List.ofFn (fun i : Fin q => rawAbsoluteRepairOffer p (m+i.val)) := by
  simp [rawAbsoluteRepairList,List.ofFn_add,Fin.natAdd,Fin.castAdd]

theorem rawAbsoluteRepairList_succ {n : ℕ} (p : RawRepairTape n) (m : ℕ) :
    rawAbsoluteRepairList p (m+1) = rawAbsoluteRepairList p m ++ [rawAbsoluteRepairOffer p m] := by
  rw [rawAbsoluteRepairList_add]
  simp

theorem rawAbsoluteRepairOffer_shift {n : ℕ} (p : RawRepairTape n) (k j : ℕ) :
    rawAbsoluteRepairOffer p (k+j) =
      (cumulativeRawPrefix (fun i => (p i).1) k +
        (rawAbsoluteRepairOffer (arrivalSuffix k p) j).1,
        (rawAbsoluteRepairOffer (arrivalSuffix k p) j).2) := by
  unfold rawAbsoluteRepairOffer cumulativeRawPrefix arrivalSuffix
  simp only
  rw [show k+j+1=k+(j+1) by omega,Finset.sum_range_add]

theorem repairChronoReplay_mapMarks {n : ℕ} (G : SimpleGraph (Fin n))
    (L : List (CheapPhysicalOffer n)) (f : CheapPhysicalOffer n→CheapPhysicalOffer n)
    (hf : ∀ z,repairOfferEdge (f z)=repairOfferEdge z)
    (a : ℝ) (c c' : CheapPhysicalOffer n→ℝ) (hc : ∀ z,c' (f z)=a*c z) :
    repairChronoReplay c' G (L.map f) =
      ((repairChronoReplay c G L).1,a*(repairChronoReplay c G L).2) := by
  induction L generalizing G with
  | nil => simp [repairChronoReplay]
  | cons z L ih =>
    have H1 : repairOfferEligible G (f z) = repairOfferEligible G z := by
      unfold repairOfferEligible
      rw [hf]
    have H2 : repairOfferMerge G (f z)=repairOfferMerge G z := by
      unfold repairOfferMerge
      rw [hf]
    by_cases hz : repairOfferEligible G z
    · simp [repairChronoReplay,H1,H2,hz,ih,hc,mul_add]
    · simp [repairChronoReplay,H1,hz,ih]

theorem repairChronoReplay_drop_rejected {n : ℕ} (G : SimpleGraph (Fin n))
    (W L : List (CheapPhysicalOffer n)) (c : CheapPhysicalOffer n→ℝ)
    (h : ∀ z∈W,¬repairOfferEligible G z) :
    repairChronoReplay c G (W++L)=repairChronoReplay c G L := by
  induction W with
  | nil => rfl
  | cons z zs ih =>
    rw [List.cons_append,repairChronoReplay,if_neg (h z (by simp))]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem repairChronoReplay_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (L : List (CheapPhysicalOffer n)) (c : CheapPhysicalOffer n→ℝ) (h : G.Connected) :
    repairChronoReplay c G L=(G,0) := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    have he : ¬repairOfferEligible G z := by
      unfold repairOfferEligible
      exact not_not_intro (h _ _)
    rw [repairChronoReplay,if_neg he,ih]

theorem actual_raw_repair_replay_stabilizes {n : ℕ} (b : ℕ) (G : SimpleGraph (Fin n))
    (p : RawRepairTape n) (h : stoppedRepairSuccessful b G p) (m : ℕ)
    (hm : stoppedRepairConsumed b G p≤m) :
    repairChronoReplay (repairNormalizedPrice n) G (rawAbsoluteRepairList p m) =
      (stoppedRepairFinalGraph b G p,stoppedRepairCost b G p) := by
  induction b generalizing G p m with
  | zero => exact repairChronoReplay_connected G _ _ h
  | succ b ih =>
    let k := firstEligibleIndex G p
    let Q := repairSelectedTail G p
    let H := repairMergeByEdge G (repairAcceptedRawMark G p).2.1
    obtain ⟨he,hs⟩ := h
    have hex := (firstEligibleIndex_iff G p k).mp ⟨he,rfl⟩
    have hM : k+1+stoppedRepairConsumed b H Q≤m := hm
    let q := m-(k+1)
    have hmq : m=k+1+q := by dsimp [q]; omega
    have hq : stoppedRepairConsumed b H Q≤q := by dsimp [q]; omega
    have Hpast : ∀ z∈rawAbsoluteRepairList p k,¬repairOfferEligible G z := by
      intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact hex.2 i.val i.isLt
    let z := rawAbsoluteRepairOffer p k
    have hbuy : repairOfferEligible G z := hex.1
    have hmerge : repairOfferMerge G z=H := rfl
    let a := repairFirstElapsed G p
    have ha : cumulativeRawPrefix (fun i => (p i).1) (k+1)=a := by
      unfold a cumulativeRawPrefix repairFirstElapsed
      rw [Finset.sum_range]
    let f : CheapPhysicalOffer n→CheapPhysicalOffer n := fun z => (a+z.1,z.2)
    have hl : (List.ofFn (fun i : Fin q => rawAbsoluteRepairOffer p (k+1+i.val))) =
        (rawAbsoluteRepairList Q q).map f := by
      rw [rawAbsoluteRepairList,List.map_ofFn]
      congr 1
      funext i
      exact (rawAbsoluteRepairOffer_shift p (k+1) i.val).trans (by rw [ha]; rfl)
    have HP (z : CheapPhysicalOffer n) :
        repairNormalizedPrice n (f z) = Real.exp a * repairNormalizedPrice n z := by
      simp [f,repairNormalizedPrice,Real.exp_add,mul_assoc]
    rw [hmq,rawAbsoluteRepairList_add,rawAbsoluteRepairList_succ,List.append_assoc,
      repairChronoReplay_drop_rejected _ _ _ _ Hpast,List.singleton_append,hl,
      repairChronoReplay,if_pos hbuy,hmerge,repairChronoReplay_mapMarks H _ f
        (fun _ => rfl) _ _ _ HP,ih H Q hs q hq]
    have hz : repairNormalizedPrice n z = Real.exp a*((4/(n:ℝ))*(repairAcceptedRawMark G p).2.2) := by
      unfold z rawAbsoluteRepairOffer repairNormalizedPrice
      rw [ha]
      rfl
    rw [hz]
    simp only [stoppedRepairFinalGraph,stoppedRepairCost,completionReadout]
    exact Prod.ext rfl (by change _ = Real.exp a * _; ring)

theorem stoppedRepair_success_ae {n : ℕ} (hn : 0<n)
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ]
    (hρ : ∀ G : SimpleGraph (Fin n), 1<components G → 0 < ρ {z | repairOfferEligible G z})
    {r : ℝ} (hr : 0<r) (b : ℕ) (G : SimpleGraph (Fin n))
    (hG : components G=b+1) (hF : G.IsAcyclic) :
    ∀ᵐ p ∂rawMarkedRepairTapeLaw r hr ρ, stoppedRepairSuccessful b G p := by
  let μ := rawMarkedRepairTapeLaw r hr ρ
  haveI : IsProbabilityMeasure μ := by
    unfold μ rawMarkedRepairTapeLaw
    letI := isProbabilityMeasure_expMeasure hr
    infer_instance
  induction b generalizing G with
  | zero =>
    exact ae_of_all _ fun p =>
      (physicalCompletion_finishes_by_one hn (PhysicalCompletionPath.stop G) hG hF
        (by norm_num : (0:ℝ)<1)).1.1
  | succ b ih =>
    have hpos : 0 < ρ {z | repairOfferEligible G z} := hρ G (by omega)
    have hsuccess : ∀ᵐ p ∂μ, firstEligibleExists G p := firstEligibleExists_ae_raw_marked G ρ hpos hr
    let R (p : RawRepairTape n) :=
      ((repairFirstElapsed G p,repairAcceptedRawMark G p),repairSelectedTail G p)
    have hmap : μ.map R =
        ((expMeasure (r * (ρ {z | repairOfferEligible G z}).toReal)).prod
          (normPoissonMeasure (ρ.restrict {z | repairOfferEligible G z}))).prod μ :=
      repair_first_joint_readout_law G ρ hpos hr
    have hTail : μ.map (repairSelectedTail G) = μ := by
      calc
        _ = (μ.map R).map Prod.snd :=
          (Measure.map_map measurable_snd (repairFirstReadout_measurable G)).symm
        _ = _ := by
          rw [hmap]
          let ν := (expMeasure (r * (ρ {z | repairOfferEligible G z}).toReal)).prod
            (normPoissonMeasure (ρ.restrict {z | repairOfferEligible G z}))
          letI : IsProbabilityMeasure ν := by
            have h := ENNReal.toReal_pos_iff.mpr ⟨hpos,measure_lt_top _ _⟩
            letI := isProbabilityMeasure_expMeasure (mul_pos hr h)
            letI : IsProbabilityMeasure (normPoissonMeasure (ρ.restrict {z | repairOfferEligible G z})) :=
              normPoissonMeasure_probability _ (by rw [Measure.restrict_apply_univ]; exact hpos.ne')
            unfold ν
            infer_instance
          change (ν.prod μ).map Prod.snd = μ
          rw [Measure.map_snd_prod,measure_univ,one_smul]
    have hAll : ∀ᵐ p ∂μ, ∀ e : CrossEdge G,
        stoppedRepairSuccessful b (completionMerge G e) (repairSelectedTail G p) := by
      apply ae_all_iff.mpr
      intro e
      have he := components_crossMerge_exact G e
      change components (completionMerge G e)+1 = _ at he
      have H := ih (completionMerge G e) (by omega) (single_intercomponent_forest hF e.prop)
      have hpres : MeasurePreserving (repairSelectedTail G) μ μ :=
        ⟨(repairFirstReadout_measurable G).snd,hTail⟩
      exact hpres.quasiMeasurePreserving.ae H
    filter_upwards [hsuccess,hAll] with p hp ha
    have H : repairOfferEligible G (repairAcceptedRawMark G p) := by
      simpa [repairAcceptedRawMark,firstEligibleIndex,hp] using Nat.find_spec hp
    let e : CrossEdge G := ⟨(repairAcceptedRawMark G p).2.1,H⟩
    exact ⟨hp,ha e⟩

theorem raw_repair_prefix_mono {n : ℕ} (p : RawRepairTape n)
    (hp : ∀ j,0≤(p j).1) : Monotone (cumulativeRawPrefix (fun j => (p j).1)) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [cumulativeRawPrefix_succ]
  exact le_add_of_nonneg_right (hp m)

theorem actual_raw_repair_horizon_eventually_exact {n : ℕ} (b : ℕ)
    (G : SimpleGraph (Fin n)) (p : RawRepairTape n) (h : stoppedRepairSuccessful b G p)
    (hp : ∀ j,0≤(p j).1)
    (hN : ∀ T : ℕ,0<T→∃ m,(fun i => (p i).1) ∈ rawHorizonSlice T m) :
    ∀ᶠ T : ℕ in atTop,
      repairChronoReplay (repairNormalizedPrice n) G
        (List.ofFn (rawHorizonReadout T (fun i => (p i).1,fun i => (p i).2.2)).2) =
        (stoppedRepairFinalGraph b G p,stoppedRepairCost b G p) := by
  let L := stoppedRepairConsumed b G p
  obtain ⟨N,hN'⟩ := exists_nat_gt (cumulativeRawPrefix (fun j => (p j).1) L)
  filter_upwards [eventually_ge_atTop (max N 1)] with T hT
  have hT' : 0<T := by omega
  obtain ⟨m,hm⟩ := hN T hT'
  have hhi := (rawHorizonSlice_iff (by positivity) _ m).mp hm
  have hNT : (N:ℝ)≤T := by exact_mod_cast (show N≤T by omega)
  have hLM : L≤m := by
    by_contra! h
    have E := raw_repair_prefix_mono p hp (show m+1≤L by omega)
    linarith only [E,hhi.2.1,hN',hNT]
  have hread :
      List.ofFn (rawHorizonReadout T (fun i => (p i).1,fun i => (p i).2.2)).2 =
        rawAbsoluteRepairList p (rawHorizonSize T (fun i => (p i).1)) := by
    unfold rawHorizonReadout rawAbsoluteRepairList
    congr 1
    funext i
    apply Prod.ext
    · change (∑ j : Fin _, (ite (j ≤ i) (p j.val).1 0)) =
        ∑ j ∈ Finset.range (i.val+1), (p j).1
      simp only [Fin.le_iff_val_le_val]
      rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then (p j).1 else 0)]
      symm
      calc
        _ = ∑ j ∈ Finset.range (i.val+1), (if j ≤ i.val then (p j).1 else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        _ = _ := by
          refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
          intro j hj hnot
          have H : ¬j ≤ i.val := by simpa [Finset.mem_range,Nat.lt_succ_iff] using hnot
          simp [H]
    · rfl
  rw [hread,rawHorizonSize_of_mem (by positivity) hm]
  exact actual_raw_repair_replay_stabilizes b G p h m hLM

#print axioms stoppedRepair_success_ae
#print axioms actual_raw_repair_horizon_eventually_exact
#print axioms actual_raw_repair_replay_stabilizes
end AABFluid
