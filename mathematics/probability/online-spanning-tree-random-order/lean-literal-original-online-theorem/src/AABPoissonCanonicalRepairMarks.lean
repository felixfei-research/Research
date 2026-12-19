import AABPoissonStoppedRepair
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def repairMarkForEdge {n : ℕ} (e : CompleteEdge n) (u : ℝ) : CheapPhysicalOffer n :=
  (0,e,u)

theorem repairMarkForEdge_measurable {n : ℕ} (e : CompleteEdge n) :
    Measurable (repairMarkForEdge e) :=
  measurable_const.prodMk (measurable_const.prodMk measurable_id)

def allOfferedRepairMarks (n : ℕ) : Measure (CheapPhysicalOffer n) :=
  (Fintype.card (CompleteEdge n):ℝ≥0∞)⁻¹ •
    ∑ e : CompleteEdge n, unitUniform.map (repairMarkForEdge e)

def eligibleRepairMarks {n : ℕ} (G : SimpleGraph (Fin n)) : Measure (CheapPhysicalOffer n) :=
  (Fintype.card (CrossEdge G):ℝ≥0∞)⁻¹ •
    ∑ e : CrossEdge G, unitUniform.map (repairMarkForEdge e.val)

def allRawRepairRate (n : ℕ) : ℝ := (4/(n:ℝ))*Fintype.card (CompleteEdge n)

theorem completeEdge_card_pos {n : ℕ} (hn : 2≤n) : 0<Fintype.card (CompleteEdge n) := by
  have H : 0<2 * Fintype.card (CompleteEdge n) := by
    rw [completeEdge_card_double]
    have h1 : 1 < n := by omega
    have hn0 : 0 < n := by omega
    have H := Nat.mul_lt_mul_of_pos_left h1 hn0
    exact Nat.sub_pos_of_lt (by simpa using H)
  omega

theorem allRawRepairRate_pos {n : ℕ} (hn : 2≤n) : 0<allRawRepairRate n := by
  have h : (0:ℝ) < Fintype.card (CompleteEdge n) := by exact_mod_cast completeEdge_card_pos hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold allRawRepairRate
  positivity

theorem allOfferedRepairMarks_probability {n : ℕ} (hn : 2≤n) :
    IsProbabilityMeasure (allOfferedRepairMarks n) := by
  have H (e : CompleteEdge n) : (unitUniform.map (repairMarkForEdge e)) Set.univ = 1 := by
    rw [Measure.map_apply (repairMarkForEdge_measurable e) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  refine ⟨?_⟩
  rw [allOfferedRepairMarks,Measure.smul_apply,smul_eq_mul,Measure.finset_sum_apply _ _ Set.univ]
  simp only [H,Finset.sum_const,Finset.card_univ,nsmul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (completeEdge_card_pos hn).ne') (ENNReal.natCast_ne_top _)

theorem allOfferedRepairMarks_restrict_cross {n : ℕ} (G : SimpleGraph (Fin n)) :
    (allOfferedRepairMarks n).restrict {z | repairOfferEligible G z} =
      (Fintype.card (CompleteEdge n):ℝ≥0∞)⁻¹ •
        ∑ e : CrossEdge G,unitUniform.map (repairMarkForEdge e.val) := by
  let E := {z : CheapPhysicalOffer n | repairOfferEligible G z}
  have hE : MeasurableSet E :=
    (MeasurableSpace.measurableSet_top (s:={e : CompleteEdge n | ¬G.Reachable e.val.1 e.val.2})).preimage
      (measurable_fst.comp measurable_snd)
  ext A hA
  change ((allOfferedRepairMarks n).restrict E) A = _
  rw [Measure.restrict_apply hA,allOfferedRepairMarks,Measure.smul_apply,Measure.smul_apply,
    Measure.finset_sum_apply _ _ (A ∩ E),Measure.finset_sum_apply _ _ A]
  congr 1
  have H (e : CompleteEdge n) :
      (unitUniform.map (repairMarkForEdge e)) (A ∩ E) =
      if ¬G.Reachable e.val.1 e.val.2 then (unitUniform.map (repairMarkForEdge e)) A else 0 := by
    rw [Measure.map_apply (repairMarkForEdge_measurable e) (hA.inter hE),
      Measure.map_apply (repairMarkForEdge_measurable e) hA]
    congr 1
    by_cases he : ¬G.Reachable e.val.1 e.val.2
    · have HE : repairMarkForEdge e ⁻¹' (A ∩ E) = repairMarkForEdge e ⁻¹' A := by
        ext u
        change repairMarkForEdge e u ∈ A ∧ (¬G.Reachable e.val.1 e.val.2) ↔ repairMarkForEdge e u ∈ A
        simp [he]
      simp [HE,he]
    · have HE : repairMarkForEdge e ⁻¹' (A ∩ E) = ∅ := by
        ext u
        change repairMarkForEdge e u ∈ A ∧ (¬G.Reachable e.val.1 e.val.2) ↔ u ∈ (∅ : Set ℝ)
        simp [he]
      simp [HE,he]
  simp_rw [H,← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp [CrossEdge]) _

theorem allOfferedRepairMarks_cross_mass {n : ℕ} (G : SimpleGraph (Fin n)) :
    allOfferedRepairMarks n {z | repairOfferEligible G z} =
      (Fintype.card (CompleteEdge n):ℝ≥0∞)⁻¹ * (Fintype.card (CrossEdge G):ℝ≥0∞) := by
  rw [← Measure.restrict_apply_univ,allOfferedRepairMarks_restrict_cross,Measure.smul_apply,
    smul_eq_mul,Measure.finset_sum_apply _ _ Set.univ]
  have H (e : CrossEdge G) : (unitUniform.map (repairMarkForEdge e.val)) Set.univ = 1 := by
    rw [Measure.map_apply (repairMarkForEdge_measurable e.val) MeasurableSet.univ,
      Set.preimage_univ,measure_univ]
  simp [H]

theorem normalized_allOfferedRepairMarks_cross {n : ℕ} (hn : 2≤n) (G : SimpleGraph (Fin n)) :
    normPoissonMeasure ((allOfferedRepairMarks n).restrict {z | repairOfferEligible G z}) =
      eligibleRepairMarks G := by
  let a : ℝ≥0∞ := Fintype.card (CompleteEdge n)
  let c : ℝ≥0∞ := Fintype.card (CrossEdge G)
  have ha0 : a≠0 := by unfold a; exact_mod_cast (completeEdge_card_pos hn).ne'
  have haT : a≠⊤ := ENNReal.natCast_ne_top _
  have hcT : c≠⊤ := ENNReal.natCast_ne_top _
  rw [normPoissonMeasure,Measure.restrict_apply_univ,allOfferedRepairMarks_cross_mass,
    allOfferedRepairMarks_restrict_cross,smul_smul,eligibleRepairMarks]
  change ((a⁻¹*c)⁻¹*a⁻¹) • _ = c⁻¹ • _
  congr 1
  rw [ENNReal.mul_inv (a:=a⁻¹) (b:=c) (Or.inr hcT) (Or.inl (by simpa using ha0)),
    inv_inv, mul_right_comm,ENNReal.mul_inv_cancel ha0 haT,one_mul]

theorem allOfferedRepairMarks_cross_rate {n : ℕ} (hn : 2≤n) (G : SimpleGraph (Fin n)) :
    allRawRepairRate n * (allOfferedRepairMarks n {z | repairOfferEligible G z}).toReal =
      completionRate G := by
  have h (t : ℕ) : ((t:ℝ≥0∞)).toReal = (t:ℝ) := ENNReal.toReal_natCast _
  have ha : (0:ℝ) < Fintype.card (CompleteEdge n) := by exact_mod_cast completeEdge_card_pos hn
  rw [allOfferedRepairMarks_cross_mass,ENNReal.toReal_mul,ENNReal.toReal_inv,h,h]
  unfold allRawRepairRate completionRate
  field_simp [ha.ne']
  <;> ring

#print axioms normalized_allOfferedRepairMarks_cross
#print axioms allOfferedRepairMarks_cross_rate
end AABFluid
