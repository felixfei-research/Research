import VBPulseParameter
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

theorem vb_pulse_T_unbounded (N : ℕ) (M : ℝ) : ∃ b∈Ico (0:ℝ) 1, M<vbPulseT N b := by
  obtain ⟨C,hC,hquad⟩ := vb_peak_quadratic N
  have hturn : 0<turn := by unfold turn; positivity
  let K := (|M|+1)*(1+C)
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨r,hr,hr'⟩ := exists_between (show (0:ℝ)<min 1 (min turn K⁻¹) by positivity)
  have hr1 : r<1 := hr'.trans_le (min_le_left _ _)
  have hrT : r<turn := hr'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrK : r<K⁻¹ := hr'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let b := 1-r^2
  have hb0 : 0≤b := by dsimp [b]; nlinarith only [hr,hr1,mul_le_mul_of_nonneg_left hr1.le hr.le]
  have hb1 : b<1 := by dsimp [b]; nlinarith only [sq_pos_of_pos hr]
  refine ⟨b,⟨hb0,hb1⟩,?_⟩
  have hden (x : ℝ) (hx : x∈Icc (0:ℝ) r) :
      vbPulseDenom N b x≤(1+C)*r^2 := by
    have hq := hquad x ⟨hx.1,hx.2.trans hr1.le⟩
    have hx2 : x^2≤r^2 := pow_le_pow_left₀ hx.1 hx.2 2
    have hq' : 1-vbPeak (N+1) x ≤ C*r^2 := hq.trans (mul_le_mul_of_nonneg_left hx2 hC.le)
    have hnon : 0≤1-vbPeak (N+1) x := sub_nonneg.mpr (vb_peak_le_one (Nat.succ_pos N) x)
    have hbq := mul_le_mul_of_nonneg_right hb1.le hnon
    unfold vbPulseDenom
    dsimp [b] at *
    nlinarith only [hq',hbq]
  have hpos : 0<(1+C)*r^2 := by positivity
  have hInt : (∫ x in (0:ℝ)..r, ((1+C)*r^2)⁻¹) ≤ ∫ x in (0:ℝ)..r, vbPulseQ N b x := by
    apply intervalIntegral.integral_mono_on hr.le intervalIntegrable_const ((vb_pulse_q_smooth N hb0 hb1).continuous.intervalIntegrable ..)
    intro x hx
    exact (inv_le_inv₀ hpos (vb_pulse_denom_pos N hb0 hb1 x)).2 (hden x hx)
  have hfull : (∫ x in (0:ℝ)..r, vbPulseQ N b x) ≤ vbPulseT N b := by
    exact intervalIntegral.integral_mono_interval le_rfl hr.le hrT.le
      (Filter.Eventually.of_forall fun x => (vb_pulse_q_pos N hb0 hb1 x).le)
      ((vb_pulse_q_smooth N hb0 hb1).continuous.intervalIntegrable ..)
  rw [intervalIntegral.integral_const, sub_zero,smul_eq_mul] at hInt
  have he : r*((1+C)*r^2)⁻¹=((1+C)*r)⁻¹ := by field_simp [hr.ne',show 1+C≠0 by linarith]
  rw [he] at hInt
  have hM : M < ((1+C)*r)⁻¹ := by
    have hrk : r*K<1 := by
      have hh := (lt_div_iff₀ hK).mp (show r < 1/K by simpa [one_div] using hrK)
      simpa [mul_comm] using hh
    have hh : (|M|+1)*((1+C)*r)<1 := by dsimp [K] at hrk; linarith only [show (|M|+1)*((1+C)*r)=r*((|M|+1)*(1+C)) by ring, hrk]
    have h := (lt_div_iff₀ (show 0<(1+C)*r by positivity)).2 hh
    exact (lt_add_of_le_of_pos (le_abs_self M) zero_lt_one).trans (by simpa [one_div] using h)
  exact hM.trans_le (hInt.trans hfull)

theorem vb_pulse_T_tune (N : ℕ) {θ : ℝ} (hθ : 0≤θ) :
    ∃ a∈Ico (0:ℝ) 1, vbPulseT N a=turn+θ := by
  obtain ⟨b,hb,hT⟩ := vb_pulse_T_unbounded N (turn+θ)
  have H : turn+θ∈Icc (vbPulseT N 0) (vbPulseT N b) := by
    rw [vb_pulse_T_zero]
    exact ⟨le_add_of_nonneg_right hθ,hT.le⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb.1 (vb_pulse_T_cont N hb.2) H
  exact ⟨a,⟨ha.1,ha.2.trans_lt hb.2⟩,he⟩

#print axioms vb_pulse_T_unbounded
#print axioms vb_pulse_T_tune
end VirasoroFull
