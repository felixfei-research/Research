import AABSolution
open Set MeasureTheory Finset
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

set_option maxHeartbeats 1000000 in
theorem local_cost_upper {K : ℕ} {h M : ℝ} {u : ℝ → Rates K} {z : ℝ → State K}
    (hu : isControl M u) (hz : Solution h u z) (L B C : ℝ≥0)
    (hL : LipschitzOnWith L (fun p : State K × Rates K => running p.1 p.2) (block K M))
    (hB : ∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B)
    (hC : ∀ p ∈ block K M, |running p.1 p.2| ≤ C)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ h) :
    (b-a)*running (z a) (average u a b) ≤
      (∫ t in a..b, running (z t) (u t)) + (L:ℝ)*B*(b-a)^2 := by
  have hx (t : ℝ) (ht : t ∈ Icc a b) : (z t,u t) ∈ block K M :=
    ⟨hz.feasible_path t ⟨ha.trans ht.1,ht.2.trans hb⟩,hu.2 t⟩
  have hza : feasible (z a) := hz.feasible_path a ⟨ha,hab.le.trans hb⟩
  have hxa (t : ℝ) : (z a,u t) ∈ block K M := ⟨hza,hu.2 t⟩
  have hsm (v : ℝ → State K) (hv : Continuous v) :
      StronglyMeasurable (fun t => running (v t) (u t)) :=
    ((joint_running_smooth K).continuous.measurable.comp (hv.measurable.prodMk hu.1)).stronglyMeasurable
  have hi := bounded_interval_integrable_vector (hsm z hz.continuous_path) hab.le
    (fun t ht => by simpa [Real.norm_eq_abs] using hC (z t,u t) (hx t ht))
  have hj := bounded_interval_integrable_vector (hsm _ continuous_const) hab.le
    (fun t _ => by simpa [Real.norm_eq_abs] using hC (z a,u t) (hxa t))
  have hm (t : ℝ) (ht : t ∈ Icc a b) :
      running (z a) (u t) ≤ running (z t) (u t)+(L:ℝ)*B*(b-a) := by
    have h := hL.dist_le_mul (z a,u t) (hxa t) (z t,u t) (hx t ht)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm (z a), dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
    have h' := state_norm_sub_le hu hz B hB a t ha ht.1 (ht.2.trans hb)
    have h'' := mul_le_mul_of_nonneg_left h' L.coe_nonneg
    have h''' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht.2 a) B.coe_nonneg) L.coe_nonneg
    linarith [(abs_le.mp h).2]
  have hd := intervalIntegral.integral_mono_on hab.le hj (hi.add intervalIntegrable_const) hm
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hd
  exact (frozen_running_jensen hu hab hza).trans (by
    convert hd using 1
    ring)

set_option maxHeartbeats 1000000 in
theorem local_cost_reverse_freeze {K : ℕ} {h M : ℝ} {u : ℝ → Rates K} {z : ℝ → State K}
    (hu : isControl M u) (hz : Solution h u z) (L B C : ℝ≥0)
    (hL : LipschitzOnWith L (fun p : State K × Rates K => running p.1 p.2) (block K M))
    (hB : ∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B)
    (hC : ∀ p ∈ block K M, |running p.1 p.2| ≤ C)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ h) :
    (∫ t in a..b, running (z t) (u t)) ≤
      (∫ t in a..b, running (z a) (u t)) + (L:ℝ)*B*(b-a)^2 := by
  have hx (t : ℝ) (ht : t ∈ Icc a b) : (z t,u t) ∈ block K M :=
    ⟨hz.feasible_path t ⟨ha.trans ht.1,ht.2.trans hb⟩,hu.2 t⟩
  have hza : feasible (z a) := hz.feasible_path a ⟨ha,hab.le.trans hb⟩
  have hxa (t : ℝ) : (z a,u t) ∈ block K M := ⟨hza,hu.2 t⟩
  have hsm (v : ℝ → State K) (hv : Continuous v) :
      StronglyMeasurable (fun t => running (v t) (u t)) :=
    ((joint_running_smooth K).continuous.measurable.comp (hv.measurable.prodMk hu.1)).stronglyMeasurable
  have hi := bounded_interval_integrable_vector (hsm z hz.continuous_path) hab.le
    (fun t ht => by simpa [Real.norm_eq_abs] using hC (z t,u t) (hx t ht))
  have hj := bounded_interval_integrable_vector (hsm _ continuous_const) hab.le
    (fun t _ => by simpa [Real.norm_eq_abs] using hC (z a,u t) (hxa t))
  have hm (t : ℝ) (ht : t ∈ Icc a b) :
      running (z t) (u t) ≤ running (z a) (u t)+(L:ℝ)*B*(b-a) := by
    have h := hL.dist_le_mul (z a,u t) (hxa t) (z t,u t) (hx t ht)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm (z a), dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
    have h' := state_norm_sub_le hu hz B hB a t ha ht.1 (ht.2.trans hb)
    have h'' := mul_le_mul_of_nonneg_left h' L.coe_nonneg
    have h''' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht.2 a) B.coe_nonneg) L.coe_nonneg
    linarith [(abs_le.mp h).1]
  have hd := intervalIntegral.integral_mono_on hab.le hi (hj.add intervalIntegrable_const) hm
  rw [intervalIntegral.integral_add hj intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hd
  convert hd using 1
  ring

#print axioms local_cost_reverse_freeze
#print axioms local_cost_upper
end OnlineTreeControl
