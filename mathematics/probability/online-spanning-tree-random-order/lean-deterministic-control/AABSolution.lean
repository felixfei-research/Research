import AABFrozen
open Set MeasureTheory Finset
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

structure Solution {K : ℕ} (h : ℝ) (u : ℝ → Rates K) (z : ℝ → State K) : Prop where
  continuous_path : Continuous z
  feasible_path : ∀ t ∈ Icc 0 h, feasible (z t)
  initial_eq : z 0 = initial K
  drift_integral : ∀ a b, 0 ≤ a → a ≤ b → b ≤ h →
    z b - z a = ∫ t in a..b, dynamics (z t) (u t)

def actualCost {K : ℕ} (h A : ℝ) (u : ℝ → Rates K) (z : ℝ → State K) : ℝ :=
    (∫ t in 0..h, running (z t) (u t)) + terminal A (z h)

theorem bounded_interval_integrable_vector {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : StronglyMeasurable f) {M a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff, uIoc_of_le hab]
  apply IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hf.aestronglyMeasurable M
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun t ht => h t ⟨ht.1.le,ht.2⟩

set_option maxHeartbeats 900000 in
theorem state_norm_sub_le {K : ℕ} {h M : ℝ} {u : ℝ → Rates K} {z : ℝ → State K}
    (hu : isControl M u) (hz : Solution h u z) (B : ℝ≥0)
    (hB : ∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
    ‖z b-z a‖ ≤ B*(b-a) := by
  rw [hz.drift_integral a b ha hab hb]
  have hm (t : ℝ) (ht : t ∈ Set.uIoc a b) : ‖dynamics (z t) (u t)‖ ≤ B := by
    rw [uIoc_of_le hab] at ht
    have hzt : feasible (z t) := hz.feasible_path t ⟨ha.trans ht.1.le,ht.2.trans hb⟩
    exact hB (z t,u t) ⟨hzt,hu.2 t⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hm

set_option maxHeartbeats 800000 in

theorem local_drift_error {K : ℕ} {h M : ℝ} {u : ℝ → Rates K} {z : ℝ → State K}
    (hu : isControl M u) (hz : Solution h u z) (L B : ℝ≥0)
    (hL : LipschitzOnWith L (fun p : State K × Rates K => dynamics p.1 p.2) (block K M))
    (hB : ∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
    ‖z b-z a-(∫ t in a..b, dynamics (z a) (u t))‖ ≤ (L:ℝ)*B*(b-a)^2 := by
  have hx (t : ℝ) (ht : t ∈ Icc a b) : (z t,u t) ∈ block K M :=
    ⟨hz.feasible_path t ⟨ha.trans ht.1,ht.2.trans hb⟩,hu.2 t⟩
  have hxa (t : ℝ) : (z a,u t) ∈ block K M :=
    ⟨hz.feasible_path a ⟨ha,hab.trans hb⟩,hu.2 t⟩
  have hsm (v : ℝ → State K) (hv : Continuous v) :
      StronglyMeasurable (fun t => dynamics (v t) (u t)) :=
    ((joint_dynamics_smooth K).continuous.measurable.comp (hv.measurable.prodMk hu.1)).stronglyMeasurable
  have hi := bounded_interval_integrable_vector (hsm z hz.continuous_path) hab (fun t ht => hB (z t,u t) (hx t ht))
  have hj := bounded_interval_integrable_vector (hsm _ continuous_const) hab (fun t _ => hB (z a,u t) (hxa t))
  rw [hz.drift_integral a b ha hab hb, ← intervalIntegral.integral_sub hi hj]
  have hm (t : ℝ) (ht : t ∈ Set.uIoc a b) :
      ‖dynamics (z t) (u t)-dynamics (z a) (u t)‖ ≤ (L:ℝ)*B*(b-a) := by
    rw [uIoc_of_le hab] at ht
    have h := hL.dist_le_mul (z t,u t) (hx t ⟨ht.1.le,ht.2⟩) (z a,u t) (hxa t)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, dist_eq_norm] at h
    have h' := state_norm_sub_le hu hz B hB a t ha ht.1.le (ht.2.trans hb)
    calc
      _ ≤ L*‖z t-z a‖ := h
      _ ≤ L*(B*(t-a)) := mul_le_mul_of_nonneg_left h' L.coe_nonneg
      _ ≤ (L:ℝ)*B*(b-a) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) B.coe_nonneg) L.coe_nonneg
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hm
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
  convert he using 1
  ring

#print axioms local_drift_error
end OnlineTreeControl
