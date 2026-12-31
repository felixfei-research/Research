import VBGlobalLeg
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

def vbPulseDenom (N : ℕ) (a x : ℝ) := 1-a*vbPeak (N+1) x
def vbPulseQ (N : ℕ) (a x : ℝ) := (vbPulseDenom N a x)⁻¹
def vbPulseT (N : ℕ) (a : ℝ) := vbPrimitive (vbPulseQ N a) turn

theorem vb_pulse_denom_pos (N : ℕ) {a : ℝ} (ha : 0≤a) (hb : a<1) (x : ℝ) :
    0<vbPulseDenom N a x := by
  unfold vbPulseDenom
  have H := mul_le_mul_of_nonneg_left (vb_peak_le_one (Nat.succ_pos N) x) ha
  linarith

theorem vb_pulse_q_smooth (N : ℕ) {a : ℝ} (ha : 0≤a) (hb : a<1) :
    ContDiff ℝ ∞ (vbPulseQ N a) := by
  unfold vbPulseQ vbPulseDenom
  exact (contDiff_const.sub (contDiff_const.mul (vb_peak_smooth (N+1)))).inv (fun x => (vb_pulse_denom_pos N ha hb x).ne')

theorem vb_pulse_q_pos (N : ℕ) {a : ℝ} (ha : 0≤a) (hb : a<1) (x : ℝ) : 0<vbPulseQ N a x :=
  inv_pos.mpr (vb_pulse_denom_pos N ha hb x)

theorem vb_pulse_q_periodic (N : ℕ) (a : ℝ) : Periodic (vbPulseQ N a) turn := by
  intro x
  simp only [vbPulseQ,vbPulseDenom,vb_peak_periodic (N+1) x]

theorem vb_pulse_T_zero (N : ℕ) : vbPulseT N 0=turn := by
  simp [vbPulseT,vbPrimitive,vbPulseQ,vbPulseDenom,intervalIntegral.integral_const]

theorem vb_pulse_T_cont (N : ℕ) {b : ℝ} (hb : b<1) : ContinuousOn (vbPulseT N) (Icc 0 b) := by
  intro a ha
  unfold vbPulseT vbPrimitive
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _=>(1-b)⁻¹)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (vb_pulse_q_smooth N hr.1 (hr.2.trans_lt hb)).continuous.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact Filter.Eventually.of_forall (fun x hx=>by
      rw [Real.norm_of_nonneg (vb_pulse_q_pos N hr.1 (hr.2.trans_lt hb) x).le]
      unfold vbPulseQ
      apply (inv_le_inv₀ (vb_pulse_denom_pos N hr.1 (hr.2.trans_lt hb) x) (by linarith)).2
      unfold vbPulseDenom
      have h := mul_le_mul_of_nonneg_left (vb_peak_le_one (Nat.succ_pos N) x) hr.1
      linarith [hr.2])
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun x hx=>by
      unfold vbPulseQ vbPulseDenom
      exact ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.inv₀
        (vb_pulse_denom_pos N ha.1 (ha.2.trans_lt hb) x).ne').continuousWithinAt)

theorem vb_peak_quadratic (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ x∈Icc (0:ℝ) 1, 1-vbPeak (N+1) x≤C*x^2 := by
  let p := vbPeak (N+1)
  have hs : ContDiff ℝ ∞ p := vb_peak_smooth _
  have hd : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.mp hs).2
  have hdd : Continuous (deriv (deriv p)) := hd.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f:=deriv (deriv p)) (s:=Icc (0:ℝ) 1) hdd.continuousOn
  have hC0 : 0≤C := (norm_nonneg _).trans (hC 0 (by simp))
  have hp0 : p 0=1 := vb_peak_zero (Nat.succ_pos N)
  have hmax : IsLocalMax p 0 := Filter.Eventually.of_forall (fun x=>by rw [hp0]; exact vb_peak_le_one (Nat.succ_pos N) x)
  have hder0 : deriv p 0=0 := hmax.deriv_eq_zero
  refine ⟨C+1,by linarith,?_⟩
  intro x hx
  have hbound (y : ℝ) (hy : y∈Icc (0:ℝ) x) : ‖deriv p y‖≤C*x := by
    have H := Convex.norm_image_sub_le_of_norm_deriv_le
      (f:=deriv p) (s:=Icc (0:ℝ) 1) (x:=0) (y:=y)
      (fun z _=>hd.differentiable (by simp) z) hC (convex_Icc _ _) (by simp)
      ⟨hy.1,hy.2.trans hx.2⟩
    rw [hder0,sub_zero,sub_zero,Real.norm_of_nonneg hy.1] at H
    exact H.trans (mul_le_mul_of_nonneg_left hy.2 hC0)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le (f:=p) (s:=Icc (0:ℝ) x)
    (x:=0) (y:=x) (fun z _=>hs.differentiable (by simp) z) hbound (convex_Icc _ _) (by simp [hx.1]) (by simp [hx.1])
  rw [hp0,sub_zero,Real.norm_of_nonneg hx.1,Real.norm_eq_abs] at H
  have H' := neg_abs_le (p x-1)
  change 1-p x≤(C+1)*x^2
  nlinarith only [H,H',sq_nonneg x]

#print axioms vb_pulse_q_smooth
#print axioms vb_pulse_T_cont
#print axioms vb_peak_quadratic
end VirasoroFull
