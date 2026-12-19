import AABPoissonCanonicalRepairMarks
open MeasureTheory MeasurableSpace ProbabilityTheory Set Filter Function Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

def canonicalRawRepairLaw {n : ℕ} (hn : 2≤n) : Measure (RawRepairTape n) := by
  letI := allOfferedRepairMarks_probability hn
  exact rawMarkedRepairTapeLaw (allRawRepairRate n) (allRawRepairRate_pos hn) (allOfferedRepairMarks n)

theorem canonicalRawRepairLaw_probability {n : ℕ} (hn : 2≤n) :
    IsProbabilityMeasure (canonicalRawRepairLaw hn) := by
  letI := allOfferedRepairMarks_probability hn
  letI := isProbabilityMeasure_expMeasure (allRawRepairRate_pos hn)
  unfold canonicalRawRepairLaw rawMarkedRepairTapeLaw
  infer_instance

theorem canonical_cross_positive {n : ℕ} (hn : 2≤n) {G : SimpleGraph (Fin n)}
    (hG : 1<components G) : 0 < allOfferedRepairMarks n {z | repairOfferEligible G z} := by
  have h : 0<Fintype.card (CrossEdge G) := by
    have H := cross_count_card_lower G
    have hpos : 0 < n*(components G-1) := Nat.mul_pos (by omega) (by omega)
    omega
  rw [allOfferedRepairMarks_cross_mass]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne' (by exact_mod_cast h.ne')

theorem canonicalStoppedCost_explicit_law {n : ℕ} (hn : 2≤n) (b : ℕ)
    (G : SimpleGraph (Fin n)) (hG : components G=b+1) :
    (canonicalRawRepairLaw hn).map (stoppedRepairCost b G) = poissonCompletionCostLaw b G := by
  let μ := canonicalRawRepairLaw hn
  haveI : IsProbabilityMeasure μ := canonicalRawRepairLaw_probability hn
  induction b generalizing G with
  | zero =>
    change μ.map (fun _ => (0:ℝ)) = Measure.dirac 0
    simp
  | succ b ih =>
    let ν := expMeasure (completionRate G)
    let ρ := allOfferedRepairMarks n
    letI : IsProbabilityMeasure ρ := allOfferedRepairMarks_probability hn
    have hρ : 0<ρ {z | repairOfferEligible G z} := canonical_cross_positive hn (by omega)
    letI : IsProbabilityMeasure ν := by
      unfold ν
      rw [← allOfferedRepairMarks_cross_rate hn G]
      exact isProbabilityMeasure_expMeasure (mul_pos (allRawRepairRate_pos hn)
        (ENNReal.toReal_pos_iff.mpr ⟨hρ,measure_lt_top ρ _⟩))
    have hStep := stoppedRepairCost_actual_law_step G b ρ hρ (allRawRepairRate_pos hn)
    change μ.map (stoppedRepairCost (b+1) G) =
      (((expMeasure (allRawRepairRate n * (ρ {z | repairOfferEligible G z}).toReal)).prod
        (normPoissonMeasure (ρ.restrict {z | repairOfferEligible G z}))).prod μ).map
        (stoppedRepairCostStep b G) at hStep
    dsimp only [ρ] at hStep
    rw [allOfferedRepairMarks_cross_rate hn G,normalized_allOfferedRepairMarks_cross hn G] at hStep
    let K (e : CrossEdge G) := unitUniform.map (repairMarkForEdge e.val)
    haveI (e : CrossEdge G) : IsProbabilityMeasure (K e) :=
      Measure.isProbabilityMeasure_map (repairMarkForEdge_measurable e.val).aemeasurable
    let c : ℝ≥0∞ := Fintype.card (CrossEdge G)
    have H : μ.map (stoppedRepairCost (b+1) G) =
      c⁻¹ • ∑ e : CrossEdge G, ((ν.prod (K e)).prod μ).map (stoppedRepairCostStep b G) := by
      rw [hStep]
      change ((ν.prod (eligibleRepairMarks G)).prod μ).map (stoppedRepairCostStep b G) = _
      unfold eligibleRepairMarks
      rw [Measure.prod_smul_right,Measure.prod_smul_left,Measure.map_smul]
      congr 1
      rw [← Measure.sum_fintype,← Measure.sum_fintype, Measure.prod_sum_right,
        Measure.prod_sum_left, Measure.map_sum (stoppedRepairCostStep_measurable b G).aemeasurable]
    rw [H,poissonCompletionCostLaw]
    change c⁻¹ • (∑ e : CrossEdge G, ((ν.prod (K e)).prod μ).map (stoppedRepairCostStep b G)) =
      c⁻¹ • ∑ e : CrossEdge G, ((ν.prod
        (unitUniform.prod (poissonCompletionCostLaw b (completionMerge G e)))).map (completionReadout n))
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    let η := (ν.prod unitUniform).prod μ
    let put : ((ℝ×ℝ)×RawRepairTape n) → ((ℝ×CheapPhysicalOffer n)×RawRepairTape n) :=
      Prod.map (Prod.map id (repairMarkForEdge e.val)) id
    have hput : Measurable put :=
      (measurable_id.prodMap (repairMarkForEdge_measurable e.val)).prodMap measurable_id
    have ha : η.map put = (ν.prod (K e)).prod μ := by
      unfold η put K
      rw [← Measure.map_prod_map _ _ (measurable_id.prodMap (repairMarkForEdge_measurable e.val)) measurable_id,
        ← Measure.map_prod_map _ _ measurable_id (repairMarkForEdge_measurable e.val),Measure.map_id,Measure.map_id]
    let tailCost := stoppedRepairCost b (completionMerge G e)
    have hCost : Measurable tailCost := stoppedRepairCost_measurable _ _
    have hcomp : components (completionMerge G e) = b+1 := by
      have H := components_crossMerge_exact G e
      change components (completionMerge G e)+1 = components G at H
      omega
    have hIH : μ.map tailCost = poissonCompletionCostLaw b (completionMerge G e) := ih _ hcomp
    let V := MeasurableEquiv.prodAssoc (α:=ℝ) (β:=ℝ) (γ:=RawRepairTape n)
    have HV : η.map V = ν.prod (unitUniform.prod μ) :=
      (measurePreserving_prodAssoc ν unitUniform μ).map_eq
    let J : (ℝ × (ℝ × RawRepairTape n)) → ℝ × (ℝ × ℝ) :=
      Prod.map id (Prod.map id tailCost)
    have hJ : Measurable J := measurable_id.prodMap (measurable_id.prodMap hCost)
    have hJmap : (ν.prod (unitUniform.prod μ)).map J =
        ν.prod (unitUniform.prod (poissonCompletionCostLaw b (completionMerge G e))) := by
      unfold J
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hCost),
        ← Measure.map_prod_map _ _ measurable_id hCost,Measure.map_id,Measure.map_id,hIH]
    have hm : stoppedRepairCostStep b G ∘ put = (completionReadout n ∘ J) ∘ V := rfl
    rw [← ha,Measure.map_map (stoppedRepairCostStep_measurable b G) hput,hm,
      ← Measure.map_map ((completionReadout_meas n).comp hJ) V.measurable,HV,
      ← Measure.map_map (completionReadout_meas n) hJ,hJmap]

theorem canonicalStoppedRepair_physical_cost {n : ℕ} (hn : 2≤n) (b : ℕ)
    (G : SimpleGraph (Fin n)) (hG : components G=b+1) {η : ℝ} (hη : 0<η) :
    (canonicalRawRepairLaw hn).map (fun p => stoppedRepairCost b G p / η) =
      poissonPhysicalCompletionCostLaw b G η ∧
    (∫ p, stoppedRepairCost b G p / η ∂canonicalRawRepairLaw hn) ≤ 4*(b:ℝ)/(n*η) := by
  have hM : Measurable (fun c : ℝ => c/η) := measurable_id.div_const η
  have hC := stoppedRepairCost_measurable b G
  have H : (canonicalRawRepairLaw hn).map (fun p => stoppedRepairCost b G p / η) =
      poissonPhysicalCompletionCostLaw b G η := by
    rw [poissonPhysicalCompletionCostLaw,← canonicalStoppedCost_explicit_law hn b G hG,
      Measure.map_map hM hC]
    rfl
  refine ⟨H,?_⟩
  have HW : Measurable (fun p => stoppedRepairCost b G p / η) := hM.comp hC
  have E := integral_map (μ:=canonicalRawRepairLaw hn) HW.aemeasurable
    (measurable_id (α:=ℝ)).aestronglyMeasurable
  change (∫ p : ℝ,p ∂(canonicalRawRepairLaw hn).map (fun p => stoppedRepairCost b G p / η)) =
    ∫ p,stoppedRepairCost b G p / η ∂canonicalRawRepairLaw hn at E
  rw [H] at E
  exact E.symm.trans_le (poissonPhysicalCompletionCostLaw_mean (show 0<n by omega) hη hG).2.2

#print axioms canonicalStoppedCost_explicit_law
#print axioms canonicalStoppedRepair_physical_cost
end AABFluid
