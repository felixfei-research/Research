import AABMarkedArrival

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

theorem marked_time_compensator_rectangle (e : E) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hs : s < 1) (B : Set ℝ) (C : Set (E → ℝ × ℝ)) (hC : MeasurableSet[markedPast E t] C) :
    genuineMarkedArrival E (C ∩ (fun u => u e) ⁻¹' (Ioc t s ×ˢ B)) =
      (∫⁻ a in Ioc t s, ∫⁻ u,
        (C ∩ (fun v : E → ℝ × ℝ => v e) ⁻¹' unseenOffer a).indicator
          (fun _ => (ENNReal.ofReal (1-a))⁻¹) u ∂genuineMarkedArrival E) * unitUniform B := by
  let m := genuineMarkedArrival E
  let f (a : ℝ) (u : E → ℝ × ℝ) :=
    (C ∩ (fun v : E → ℝ × ℝ => v e) ⁻¹' unseenOffer a).indicator
          (fun _ => (ENNReal.ofReal (1-a))⁻¹) u
  have ht1 := hts.trans_lt hs
  have hC' : MeasurableSet C := markedPast_le t C hC
  have hS (a : ℝ) : MeasurableSet (C ∩ (fun u : E → ℝ × ℝ => u e) ⁻¹' unseenOffer a) :=
    hC'.inter (((measurableSet_Ioi : MeasurableSet (Ioi a)).prod MeasurableSet.univ).preimage
      (measurable_pi_apply e))
  have hc (a : ℝ) (ha : a ∈ Ioc t s) :
      (∫⁻ u, f a u ∂m) = (ENNReal.ofReal (1-t))⁻¹ *
        m (C ∩ (fun v : E → ℝ × ℝ => v e) ⁻¹' unseenOffer t) := by
    have hpos : ENNReal.ofReal (1-a) ≠ 0 := (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (ha.2.trans_lt hs))).ne'
    have hsub : unseenOffer a ⊆ unseenOffer t := fun p hp => ⟨ha.1.trans hp.1,hp.2⟩
    change (∫⁻ u, (C ∩ (fun v : E → ℝ × ℝ => v e) ⁻¹' unseenOffer a).indicator
      (fun _ => (ENNReal.ofReal (1-a))⁻¹) u ∂m) = _
    rw [lintegral_indicator_const (hS a),actual_marker_past_density e ht ht1 _ hsub C hC,
      offer_unseen_mass (ht.trans ha.1.le)]
    rw [div_eq_mul_inv,← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top,one_mul]
  let p := (ENNReal.ofReal (1-t))⁻¹ * m (C ∩ (fun v : E → ℝ × ℝ => v e) ⁻¹' unseenOffer t)
  have he : (∫⁻ a in Ioc t s, ∫⁻ u, f a u ∂m) = p * ENNReal.ofReal (s-t) := by
    calc
      _ = ∫⁻ _ in Ioc t s,p := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        exact hc a ha
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc]
  change _ = (∫⁻ a in Ioc t s, ∫⁻ u, f a u ∂m) * unitUniform B
  rw [he,actual_marked_arrival_interval e ht hs.le ht1 B C hC]
  unfold p
  rw [div_eq_mul_inv]
  ac_rfl

#print axioms marked_time_compensator_rectangle
end AABFluid
