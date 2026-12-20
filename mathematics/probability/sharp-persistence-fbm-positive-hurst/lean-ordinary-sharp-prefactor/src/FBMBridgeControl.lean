import FBMTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
The genuine endpoint-invisible perturbation for the positive-Hurst fBM
killed kernel. A single selected fast driver in the H subsystem is perturbed
by the explicit L² Cameron–Martin direction from the manuscript: the entire
two-aggregate whitened endpoint state is unchanged and the interior
observation decreases by the actual positive polynomial bump.

No assertion about the conditional survival probability or endpoint density
is used in proving the deterministic direction.
-/

noncomputable section
set_option maxHeartbeats 800000

open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology Interval

namespace PositiveHurstFBM

def bridgeBump (s u : ℝ) : ℝ := u^2*(s-u)^2

private def bridgeBumpD (s u : ℝ) : ℝ := 2*u*(s-u)^2 - 2*u^2*(s-u)

private def bridgeBumpDD (s u : ℝ) : ℝ := 2*(s-u)^2 - 8*u*(s-u) + 2*u^2

private def bridgeZ (s b ρ u : ℝ) : ℝ := (-bridgeBumpD s u - ρ*bridgeBump s u)/b
private def bridgeZD (s b ρ u : ℝ) : ℝ := (-bridgeBumpDD s u - ρ*bridgeBumpD s u)/b
private def bridgeAmplitude (s b ρ lam u : ℝ) : ℝ :=
  (bridgeZD s b ρ u + lam*bridgeZ s b ρ u)/Real.sqrt (2*lam)

private theorem hasDerivAt_bridgeBump (s u : ℝ) :
    HasDerivAt (bridgeBump s) (bridgeBumpD s u) u := by
  unfold bridgeBump bridgeBumpD
  have hi := hasDerivAt_id u
  have hj := (hasDerivAt_const u s).sub hi
  convert (hi.pow 2).mul (hj.pow 2) using 1 <;> simp <;> ring

private theorem hasDerivAt_bridgeBumpD (s u : ℝ) :
    HasDerivAt (bridgeBumpD s) (bridgeBumpDD s u) u := by
  unfold bridgeBumpD bridgeBumpDD
  have hi := hasDerivAt_id u
  have hj := (hasDerivAt_const u s).sub hi
  convert ((hi.const_mul 2).mul (hj.pow 2)).sub (((hi.pow 2).const_mul 2).mul hj) using 1 <;>
    simp <;> ring

private theorem hasDerivAt_bridgeZ (s b ρ u : ℝ) :
    HasDerivAt (bridgeZ s b ρ) (bridgeZD s b ρ u) u := by
  unfold bridgeZ bridgeZD
  exact (((hasDerivAt_bridgeBumpD s u).neg).sub ((hasDerivAt_bridgeBump s u).const_mul ρ)).div_const b

private theorem continuous_bridgeAmplitude (s b ρ lam : ℝ) :
    Continuous (bridgeAmplitude s b ρ lam) := by
  unfold bridgeAmplitude bridgeZ bridgeZD bridgeBump bridgeBumpD bridgeBumpDD
  fun_prop

theorem bridgeBump_pos (s : ℝ) {u : ℝ} (h : u ∈ Ioo 0 s) : 0 < bridgeBump s u :=
  mul_pos (pow_pos h.1 _) (pow_pos (sub_pos.mpr h.2) _)

private theorem bridgeZ_zero (s b ρ : ℝ) : bridgeZ s b ρ 0 = 0 := by
  simp [bridgeZ, bridgeBump, bridgeBumpD]

private theorem bridgeZ_end (s b ρ : ℝ) : bridgeZ s b ρ s = 0 := by
  simp [bridgeZ, bridgeBump, bridgeBumpD]

private def bridgeWhite (s b ρ lam : ℝ) : ℝ → ℝ :=
  (Ioc 0 s).indicator (bridgeAmplitude s b ρ lam)

private theorem bridgeWhite_memLp (s b ρ lam : ℝ) :
    MemLp (bridgeWhite s b ρ lam) 2 (volume : Measure ℝ) := by
  have hm : Measurable (bridgeWhite s b ρ lam) :=
    (continuous_bridgeAmplitude s b ρ lam).measurable.indicator measurableSet_Ioc
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have he : (fun u ↦ (bridgeWhite s b ρ lam u)^2) =
      (Ioc 0 s).indicator (fun u ↦ (bridgeAmplitude s b ρ lam u)^2) := by
    funext u
    by_cases h : u ∈ Ioc (0 : ℝ) s <;> simp [bridgeWhite, h]
  rw [he, integrable_indicator_iff measurableSet_Ioc]
  exact ((continuous_bridgeAmplitude s b ρ lam).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private def bridgeTimeVector (s b ρ lam : ℝ) : WhiteTime :=
  (bridgeWhite_memLp s b ρ lam).toLp (bridgeWhite s b ρ lam)

private def bridgePrimitive (s b ρ lam q t u : ℝ) : ℝ :=
  Real.exp (q*(u-t)) * (bridgeZ s b ρ u - ((lam-q)/b)*bridgeBump s u) / Real.sqrt (2*lam)

private theorem hasDerivAt_bridgePrimitive {b ρ lam q : ℝ} (hb : b ≠ 0) (hl : 0 < lam)
    (hq : q = ρ ∨ q = lam) (s t u : ℝ) :
    HasDerivAt (bridgePrimitive s b ρ lam q t)
      (Real.exp (q*(u-t)) * bridgeAmplitude s b ρ lam u) u := by
  have hf : HasDerivAt (fun v : ℝ ↦ q*(v-t)) q u := by
    simpa only [mul_one] using ((hasDerivAt_id u).sub_const t).const_mul q
  have he : HasDerivAt (fun v : ℝ ↦ Real.exp (q*(v-t))) (Real.exp (q*(u-t))*q) u :=
    hf.exp
  have hz := (hasDerivAt_bridgeZ s b ρ u).sub ((hasDerivAt_bridgeBump s u).const_mul ((lam-q)/b))
  unfold bridgePrimitive
  have hc : Real.sqrt (2*lam) ≠ 0 := (Real.sqrt_pos.2 (mul_pos zero_lt_two hl)).ne'
  convert (he.mul hz).div_const (Real.sqrt (2*lam)) using 1
  rcases hq with hq | hq <;> subst q <;> simp only [Pi.sub_apply] <;>
    unfold bridgeAmplitude bridgeZ <;> field_simp [hb,hc] <;> ring

private theorem bridge_integral_timeExp {s b ρ lam q t : ℝ} (hb : b ≠ 0) (hl : 0 < lam)
    (hq : q = ρ ∨ q = lam) (ht : t ∈ Icc (0 : ℝ) s) :
    (∫ u, timeExp q t u * bridgeWhite s b ρ lam u) =
      (bridgeZ s b ρ t - ((lam-q)/b)*bridgeBump s t) / Real.sqrt (2*lam) := by
  have he : (fun u ↦ timeExp q t u * bridgeWhite s b ρ lam u) =
      (Ioc 0 t).indicator (fun u ↦ Real.exp (q*(u-t))*bridgeAmplitude s b ρ lam u) := by
    funext u
    by_cases ht' : u ≤ t
    · have hs' : u ≤ s := ht'.trans ht.2
      by_cases h0 : 0 < u
      · simp [timeExp, bridgeWhite, ht', hs', h0]
      · simp [timeExp, bridgeWhite, ht', hs', h0]
    · simp [timeExp, ht']
  rw [he, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht.1]
  have hc : Continuous (fun u ↦ Real.exp (q*(u-t))*bridgeAmplitude s b ρ lam u) :=
    (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (q*(u-t)))).mul
      (continuous_bridgeAmplitude s b ρ lam)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_bridgePrimitive hb hl hq s t u) (hc.intervalIntegrable 0 t)]
  simp [bridgePrimitive, bridgeZ_zero, bridgeBump, sub_self]

private theorem inner_exp_bridgeTime {s b ρ lam q t : ℝ} (hb : b ≠ 0) (hl : 0 < lam)
    (hq : q = ρ ∨ q = lam) (hq0 : 0 < q) (ht : t ∈ Icc (0 : ℝ) s) :
    ⟪expVector q t hq0, bridgeTimeVector s b ρ lam⟫_ℝ =
      (bridgeZ s b ρ t - ((lam-q)/b)*bridgeBump s t) / Real.sqrt (2*lam) := by
  rw [L2.inner_def, ← bridge_integral_timeExp hb hl hq ht]
  apply integral_congr_ae
  filter_upwards [(timeExp_memLp hq0 t).coeFn_toLp, (bridgeWhite_memLp s b ρ lam).coeFn_toLp] with u hu hv
  change ⟪((timeExp_memLp hq0 t).toLp (timeExp q t)) u,
      ((bridgeWhite_memLp s b ρ lam).toLp (bridgeWhite s b ρ lam)) u⟫_ℝ =
     timeExp q t u * bridgeWhite s b ρ lam u
  rw [hu,hv]
  simp [mul_comm]

private theorem inner_fast_bridgeTime {s b ρ lam t : ℝ} (hb : b ≠ 0) (hl : 0 < lam)
    (ht : t ∈ Icc (0 : ℝ) s) :
    ⟪fastVector lam t hl, bridgeTimeVector s b ρ lam⟫_ℝ = bridgeZ s b ρ t := by
  rw [fastVector, real_inner_smul_left, inner_exp_bridgeTime hb hl (Or.inr rfl) hl ht]
  simp only [sub_self, zero_div, zero_mul, sub_zero]
  field_simp [(Real.sqrt_pos.2 (mul_pos zero_lt_two hl)).ne']

private theorem inner_slow_bridgeTime {s b ρ lam t : ℝ} (hb : b ≠ 0) (hr : 0 < ρ) (hgap : ρ < lam)
    (ht : t ∈ Icc (0 : ℝ) s) :
    ⟪slowVector b ρ lam t hr (hr.trans hgap), bridgeTimeVector s b ρ lam⟫_ℝ = -bridgeBump s t := by
  have hl := hr.trans hgap
  rw [slowVector, real_inner_smul_left, inner_sub_left,
    inner_exp_bridgeTime hb hl (Or.inl rfl) hr ht, inner_exp_bridgeTime hb hl (Or.inr rfl) hl ht]
  have hc := (Real.sqrt_pos.2 (mul_pos zero_lt_two hl)).ne'
  field_simp [hb,hc,(sub_pos.mpr hgap).ne']
  ring

private theorem bridge_coupling_ne_zero (H : PositiveHurst) (i : Bool) (n : ℕ) :
    coupling H.h i n ≠ 0 := by
  have hgap := paper_rate_gap H i n
  have hr := paper_rate_slow_pos H i
  have hsq : 0 < fastRate H.h n ^ 2 - slowRate H.h i ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hgap hr.le two_ne_zero)
  exact (Real.sqrt_pos.2 (mul_pos (mul_pos (paper_slowMass_pos H i)
    (binomTail_pos_of_hurst H.h H.hhalf H.hone n)) hsq)).ne'

def bridgeInput (H : PositiveHurst) (s : ℝ) : WhiteChannels :=
  lp.single 2 ((true,0) : Channel)
    (bridgeTimeVector s (coupling H.h true 0) (slowRate H.h true) (fastRate H.h 0))

private theorem inner_aggregateSlow_bridgeInput (H : PositiveHurst) {s t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) s) (i : Bool) :
    ⟪aggregateSlow H i t, bridgeInput H s⟫_ℝ = if i = true then -bridgeBump s t else 0 := by
  unfold aggregateSlow bridgeInput
  rw [lp.inner_single_right, blockVector_apply]
  cases i
  · simp [blockRow]
  · simp only [blockRow, if_true]
    exact inner_slow_bridgeTime (bridge_coupling_ne_zero H true 0)
      (paper_rate_slow_pos H true) (paper_rate_gap H true 0) ht

theorem inner_observation_bridgeInput (H : PositiveHurst) {s t : ℝ} (ht : t ∈ Icc (0 : ℝ) s) :
    ⟪aggregateX H t, bridgeInput H s⟫_ℝ = -bridgeBump s t := by
  unfold aggregateX
  rw [inner_add_left, inner_aggregateSlow_bridgeInput H ht true, inner_aggregateSlow_bridgeInput H ht false]
  simp

private theorem inner_aggregateFast_bridgeInput (H : PositiveHurst) {s t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) s) (i : Bool) (n : ℕ) :
    ⟪aggregateFast H i n t, bridgeInput H s⟫_ℝ =
      if (i,n) = (true,0) then bridgeZ s (coupling H.h true 0) (slowRate H.h true) t else 0 := by
  unfold aggregateFast bridgeInput
  rw [lp.inner_single_left]
  by_cases h : (i,n) = (true,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp only [if_true, lp.single_apply_self]
    exact inner_fast_bridgeTime (bridge_coupling_ne_zero H true 0) (paper_rate_fast_pos H 0) ht
  · rw [lp.single_apply_ne 2 ((true,0) : Channel) _ h, inner_zero_right, if_neg h]

private theorem inner_aggregateU_bridgeInput_endpoint (H : PositiveHurst) {s t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) s) (hend : t = 0 ∨ t = s) (i : Bool) :
    ⟪aggregateU H i t, bridgeInput H s⟫_ℝ = 0 := by
  unfold aggregateU bridgeInput
  rw [real_inner_smul_left, lp.inner_single_right, blockVector_apply]
  cases i
  · simp [blockRow]
  · simp only [blockRow, if_true, paperResidual, residualVector, inner_sub_left, real_inner_smul_left]
    rw [inner_slow_bridgeTime (bridge_coupling_ne_zero H true 0)
        (paper_rate_slow_pos H true) (paper_rate_gap H true 0) ht,
      inner_fast_bridgeTime (bridge_coupling_ne_zero H true 0) (paper_rate_fast_pos H 0) ht]
    rcases hend with h | h <;> subst t <;> simp [bridgeBump, bridgeZ_zero, bridgeZ_end]

theorem inner_latent_bridgeInput_endpoint (H : PositiveHurst) {s t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) s) (hend : t = 0 ∨ t = s) (i : LatentCoordinate) :
    ⟪latentVector H t i, bridgeInput H s⟫_ℝ = 0 := by
  rcases i with i | ⟨i,n⟩
  · exact inner_aggregateU_bridgeInput_endpoint H ht hend i
  · change ⟪aggregateFast H i n t, bridgeInput H s⟫_ℝ = 0
    rw [inner_aggregateFast_bridgeInput H ht i n]
    rcases hend with h | h <;> subst t <;> simp [bridgeZ_zero, bridgeZ_end]

theorem bridgeInput_ne_zero (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    bridgeInput H s ≠ 0 := by
  have ht : s/2 ∈ Ioo (0 : ℝ) s := ⟨by linarith, by linarith⟩
  have hm := inner_observation_bridgeInput H (Ioo_subset_Icc_self ht)
  intro h
  rw [h, inner_zero_right] at hm
  linarith [bridgeBump_pos s ht]

/-- In the exact isonormal source space, the single future direction is
invisible to every initial/terminal state coordinate, but strictly decreases
the original observation at every interior time. -/
theorem endpoint_invisible_bridge_direction (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    ∃ h : WhiteChannels, h ≠ 0 ∧
      (∀ i, ⟪latentVector H 0 i, h⟫_ℝ = 0 ∧ ⟪latentVector H s i, h⟫_ℝ = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) s, ⟪aggregateX H t, h⟫_ℝ = -bridgeBump s t) ∧
      (∀ t ∈ Ioo (0 : ℝ) s, ⟪aggregateX H t, h⟫_ℝ < 0) := by
  refine ⟨bridgeInput H s, bridgeInput_ne_zero H hs, ?_, (fun _ ht ↦ inner_observation_bridgeInput H ht), ?_⟩
  · intro i
    exact ⟨inner_latent_bridgeInput_endpoint H ⟨le_rfl,hs.le⟩ (Or.inl rfl) i,
      inner_latent_bridgeInput_endpoint H ⟨hs.le,le_rfl⟩ (Or.inr rfl) i⟩
  · intro t ht
    rw [inner_observation_bridgeInput H (Ioo_subset_Icc_self ht)]
    exact neg_neg_of_pos (bridgeBump_pos s ht)

#print axioms inner_observation_bridgeInput
#print axioms inner_latent_bridgeInput_endpoint
#print axioms endpoint_invisible_bridge_direction

end PositiveHurstFBM
