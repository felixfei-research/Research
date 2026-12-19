import AABPoissonRepairJointStep
open MeasureTheory MeasurableSpace ProbabilityTheory Set Filter Function Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

def repairMergeByEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : CompleteEdge n) :
    SimpleGraph (Fin n) := G ⊔ singletonEdge e.val.1 e.val.2

def stoppedRepairCost {n : ℕ} : ℕ → SimpleGraph (Fin n) → RawRepairTape n → ℝ
  | 0,_,_ => 0
  | b+1,G,p =>
    let s := repairFirstElapsed G p
    let w := repairAcceptedRawMark G p
    let next := stoppedRepairCost b (repairMergeByEdge G w.2.1) (repairSelectedTail G p)
    completionReadout n (s,w.2.2,next)

def stoppedRepairFinalGraph {n : ℕ} : ℕ → SimpleGraph (Fin n) → RawRepairTape n → SimpleGraph (Fin n)
  | 0,G,_ => G
  | b+1,G,p =>
    let w := repairAcceptedRawMark G p
    stoppedRepairFinalGraph b (repairMergeByEdge G w.2.1) (repairSelectedTail G p)

def stoppedRepairCostStep {n : ℕ} (b : ℕ) (G : SimpleGraph (Fin n))
    (t : (ℝ × CheapPhysicalOffer n) × RawRepairTape n) : ℝ :=
  completionReadout n (t.1.1,t.1.2.2.2,
    stoppedRepairCost b (repairMergeByEdge G t.1.2.2.1) t.2)

theorem stoppedRepairCost_measurable {n : ℕ} (b : ℕ) (G : SimpleGraph (Fin n)) :
    Measurable (stoppedRepairCost b G) := by
  induction b generalizing G with
  | zero => exact measurable_const
  | succ b ih =>
    let R (p : RawRepairTape n) :=
      ((repairFirstElapsed G p,repairAcceptedRawMark G p),repairSelectedTail G p)
    have hR : Measurable R := repairFirstReadout_measurable G
    have he : Measurable (fun p : RawRepairTape n => (R p).1.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hR)))
    have hh : Measurable (fun p : RawRepairTape n =>
        stoppedRepairCost b (repairMergeByEdge G (R p).1.2.2.1) (R p).2) :=
      poisson_measurable_finite_choice (fun p : RawRepairTape n => (R p).1.2.2.1)
        (fun e => (MeasurableSpace.measurableSet_top (s:={e})).preimage he)
        (fun e p => stoppedRepairCost b (repairMergeByEdge G e) (R p).2)
        (fun e => (ih (repairMergeByEdge G e)).comp (measurable_snd.comp hR))
    exact (completionReadout_meas n).comp ((measurable_fst.comp (measurable_fst.comp hR)).prodMk
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hR)))).prodMk hh))

theorem stoppedRepairCostStep_measurable {n : ℕ} (b : ℕ) (G : SimpleGraph (Fin n)) :
    Measurable (stoppedRepairCostStep b G) := by
  let W := (ℝ × CheapPhysicalOffer n) × RawRepairTape n
  have he : Measurable (fun p : W => p.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hh : Measurable (fun p : W =>
      stoppedRepairCost b (repairMergeByEdge G p.1.2.2.1) p.2) :=
    poisson_measurable_finite_choice (fun p : W => p.1.2.2.1)
      (fun e => (MeasurableSpace.measurableSet_top (s:={e})).preimage he)
      (fun e p => stoppedRepairCost b (repairMergeByEdge G e) p.2)
      (fun e => (stoppedRepairCost_measurable b (repairMergeByEdge G e)).comp measurable_snd)
  exact (completionReadout_meas n).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk hh))

theorem stoppedRepairCost_actual_law_step {n : ℕ} (G : SimpleGraph (Fin n)) (b : ℕ)
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ]
    (hq : 0 < ρ {z | repairOfferEligible G z}) {r : ℝ} (hr : 0<r) :
    let q := (ρ {z | repairOfferEligible G z}).toReal
    let μ := rawMarkedRepairTapeLaw r hr ρ
    μ.map (stoppedRepairCost (b+1) G) =
      (((expMeasure (r*q)).prod (normPoissonMeasure (ρ.restrict {z | repairOfferEligible G z}))).prod μ).map
        (stoppedRepairCostStep b G) := by
  intro q μ
  rw [← repair_first_joint_readout_law G ρ hq hr,
    Measure.map_map (stoppedRepairCostStep_measurable b G) (repairFirstReadout_measurable G)]
  rfl

theorem stoppedRepairFinal_actual_tree {n : ℕ} (hn : 0<n)
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ]
    (hρ : ∀ G : SimpleGraph (Fin n), 1<components G → 0 < ρ {z | repairOfferEligible G z})
    {r : ℝ} (hr : 0<r) (b : ℕ) (G : SimpleGraph (Fin n))
    (hG : components G=b+1) (hF : G.IsAcyclic) :
    ∀ᵐ p ∂rawMarkedRepairTapeLaw r hr ρ, (stoppedRepairFinalGraph b G p).IsTree := by
  let μ := rawMarkedRepairTapeLaw r hr ρ
  haveI : IsProbabilityMeasure μ := by
    unfold μ rawMarkedRepairTapeLaw
    letI := isProbabilityMeasure_expMeasure hr
    infer_instance
  induction b generalizing G with
  | zero =>
    exact ae_of_all _ fun p => by
      change G.IsTree
      exact ⟨(physicalCompletion_finishes_by_one hn (PhysicalCompletionPath.stop G) hG hF
        (by norm_num : (0:ℝ)<1)).1.1,hF⟩
  | succ b ih =>
    have hpos : 0 < ρ {z | repairOfferEligible G z} := hρ G (by omega)
    have hsuccess : ∀ᵐ p ∂μ, firstEligibleExists G p := firstEligibleExists_ae_raw_marked G ρ hpos hr
    let R (p : RawRepairTape n) :=
      ((repairFirstElapsed G p,repairAcceptedRawMark G p),repairSelectedTail G p)
    have hmap := repair_first_joint_readout_law G ρ hpos hr
    let σ := (μ.map R)
    have hMarg : σ.map Prod.snd = μ := by
      unfold σ
      change (μ.map R).map Prod.snd = μ
      change (μ.map (fun p => ((repairFirstElapsed G p,repairAcceptedRawMark G p),repairSelectedTail G p))).map Prod.snd = μ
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
      rw [Measure.map_snd_prod, measure_univ,one_smul]
    have hTail : μ.map (repairSelectedTail G) = μ := by
      calc
        _ = (μ.map R).map Prod.snd :=
          (Measure.map_map measurable_snd (repairFirstReadout_measurable G)).symm
        _ = _ := hMarg
    have hOne (e : CrossEdge G) :
        ∀ᵐ p ∂μ, (stoppedRepairFinalGraph b (completionMerge G e) (repairSelectedTail G p)).IsTree := by
      have he := components_crossMerge_exact G e
      have HC : components (completionMerge G e) = b+1 := by
        change components (completionMerge G e)+1 = _ at he
        omega
      have HF : (completionMerge G e).IsAcyclic := single_intercomponent_forest hF e.prop
      have H := ih (completionMerge G e) HC HF
      have hpres : MeasurePreserving (repairSelectedTail G) μ μ :=
        ⟨(repairFirstReadout_measurable G).snd,hTail⟩
      exact hpres.quasiMeasurePreserving.ae H
    have hAll : ∀ᵐ p ∂μ, ∀ e : CrossEdge G,
        (stoppedRepairFinalGraph b (completionMerge G e) (repairSelectedTail G p)).IsTree :=
      ae_all_iff.mpr hOne
    filter_upwards [hsuccess,hAll] with p hp ha
    have hp' := Nat.find_spec hp
    have H : repairOfferEligible G (repairAcceptedRawMark G p) := by
      simpa [repairAcceptedRawMark,firstEligibleIndex,hp] using hp'
    let e : CrossEdge G := ⟨(repairAcceptedRawMark G p).2.1,H⟩
    exact ha e

#print axioms stoppedRepairCost_actual_law_step
#print axioms stoppedRepairFinal_actual_tree
end AABFluid
