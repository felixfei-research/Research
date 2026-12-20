import FBMRationalPath
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Continuous modification of the actual ordinary fBM causal realization. The
reference is only an existing continuous normalized ordinary-fBM process.
Known rational local uniform continuity gives a measurable continuous
extension, while the exact original-time L² increment variance identifies its
value at every real nonnegative time. No killed-kernel result is claimed.
-/

noncomputable section
set_option maxHeartbeats 500000

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

private theorem exists_ratApprox (t : ℝ≥0) (n : ℕ) :
    ∃ q : RationalClock, (t : ℝ) < rationalTime q ∧
      rationalTime q < (t : ℝ) + 1/((n : ℝ)+1) := by
  have hn : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
  obtain ⟨q, hq₁,hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hn)
  have hq0R : (0 : ℝ) ≤ (q : ℝ) := t.2.trans hq₁.le
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0R
  exact ⟨⟨q,hq0⟩, hq₁,hq₂⟩

def ratApprox (t : ℝ≥0) (n : ℕ) : RationalClock :=
  Classical.choose (exists_ratApprox t n)

theorem ratApprox_spec (t : ℝ≥0) (n : ℕ) :
    (t : ℝ) < rationalTime (ratApprox t n) ∧
      rationalTime (ratApprox t n) < (t : ℝ) + 1/((n : ℝ)+1) :=
  Classical.choose_spec (exists_ratApprox t n)

theorem ratApprox_upper (t : ℝ≥0) (n : ℕ) :
    rationalTime (ratApprox t n) ≤ (t : ℝ) + 1 := by
  have hrec : (1 : ℝ)/((n : ℝ)+1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (ratApprox_spec t n).2.le.trans (add_le_add_left hrec _)

theorem ratApprox_tendsto (t : ℝ≥0) :
    Tendsto (fun n ↦ rationalTime (ratApprox t n)) atTop (𝓝 (t : ℝ)) := by
  have hup : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1/((n : ℝ)+1)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n ↦ (ratApprox_spec t n).1.le) (fun n ↦ (ratApprox_spec t n).2.le)

def extendRational (f : RationalClock → ℝ) (t : ℝ≥0) : ℝ :=
  Filter.limsup (fun n ↦ f (ratApprox t n)) atTop

theorem measurable_extendRational (t : ℝ≥0) :
    Measurable (fun f : RationalClock → ℝ ↦ extendRational f t) :=
  Measurable.limsup (fun n ↦ measurable_pi_apply (ratApprox t n))

theorem extendRational_tendsto {f : RationalClock → ℝ} (hf : RationalPathRegular f) (t : ℝ≥0) :
    Tendsto (fun n ↦ f (ratApprox t n)) atTop (𝓝 (extendRational f t)) := by
  have hc : CauchySeq (fun n ↦ f (ratApprox t n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨m,hm⟩ := exists_nat_ge ((t : ℝ)+1)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨k,hk⟩ := hf m n
    let d : ℝ := 1/((k : ℝ)+1)
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (ratApprox_tendsto t) (d/2) (half_pos hd)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hpq : |rationalTime (ratApprox t p)-rationalTime (ratApprox t q)| < d := by
      have hp' := hN p hp
      have hq' := hN q hq
      rw [Real.dist_eq] at hp' hq'
      calc
        _ ≤ |rationalTime (ratApprox t p)-(t : ℝ)| +
          |(t : ℝ)-rationalTime (ratApprox t q)| := abs_sub_le _ _ _
        _ < d := by rw [abs_sub_comm (t : ℝ)]; linarith
    rw [Real.dist_eq]
    exact (hk (ratApprox t p) (ratApprox t q)
      ⟨(ratApprox_upper t p).trans hm, (ratApprox_upper t q).trans hm, hpq⟩).trans_lt hn
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  change Tendsto _ _ (𝓝 (Filter.limsup (fun n ↦ f (ratApprox t n)) atTop))
  rwa [hL.limsup_eq]

theorem extendRational_agrees {f : RationalClock → ℝ} (hf : RationalPathRegular f)
    (u : RationalClock) : extendRational f ⟨rationalTime u, rationalTime_nonneg u⟩ = f u := by
  let t : ℝ≥0 := ⟨rationalTime u, rationalTime_nonneg u⟩
  change extendRational f t = f u
  apply tendsto_nhds_unique (extendRational_tendsto hf t)
  refine Metric.tendsto_atTop.mpr fun ε he ↦ ?_
  obtain ⟨m,hm⟩ := exists_nat_ge ((t : ℝ)+1)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  obtain ⟨k,hk⟩ := hf m n
  let d : ℝ := 1/((k : ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (ratApprox_tendsto t) d hd
  refine ⟨N, fun j hj ↦ ?_⟩
  have hu : rationalTime u ≤ m := (show (t : ℝ) ≤ (t : ℝ)+1 by linarith).trans hm
  have hclose := hN j hj
  rw [Real.dist_eq] at hclose ⊢
  exact (hk (ratApprox t j) u ⟨(ratApprox_upper t j).trans hm, hu, hclose⟩).trans_lt hn

theorem continuous_extendRational {f : RationalClock → ℝ} (hf : RationalPathRegular f) :
    Continuous (extendRational f) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε he ↦ ?_
  obtain ⟨m,hm⟩ := exists_nat_ge ((t : ℝ)+2)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  obtain ⟨k,hk⟩ := hf m n
  let d : ℝ := 1/((k : ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min 1 (d/3), lt_min zero_lt_one (by positivity), fun y hy ↦ ?_⟩
  change |(y : ℝ)-(t : ℝ)| < min 1 (d/3) at hy
  have hy1 := hy.trans_le (min_le_left _ _)
  have hyd := hy.trans_le (min_le_right _ _)
  have hyUpper : (y : ℝ) < (t : ℝ)+1 := by linarith [le_abs_self ((y : ℝ)-(t : ℝ))]
  have hyM (p : ℕ) : rationalTime (ratApprox y p) ≤ (m : ℝ) :=
    (ratApprox_upper y p).trans ((show (y : ℝ)+1 ≤ (t : ℝ)+2 by linarith).trans hm)
  have htM (p : ℕ) : rationalTime (ratApprox t p) ≤ (m : ℝ) :=
    (ratApprox_upper t p).trans ((show (t : ℝ)+1 ≤ (t : ℝ)+2 by linarith).trans hm)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hn
  refine le_of_tendsto ((extendRational_tendsto hf y).sub (extendRational_tendsto hf t)).abs ?_
  obtain ⟨Ny,hNy⟩ := Metric.tendsto_atTop.mp (ratApprox_tendsto y) (d/3) (by positivity)
  obtain ⟨Nt,hNt⟩ := Metric.tendsto_atTop.mp (ratApprox_tendsto t) (d/3) (by positivity)
  filter_upwards [eventually_ge_atTop (max Ny Nt)] with p hp
  have pY := hNy p ((le_max_left _ _).trans hp)
  have pT := hNt p ((le_max_right _ _).trans hp)
  rw [Real.dist_eq] at pY pT
  have hclose : |rationalTime (ratApprox y p)-rationalTime (ratApprox t p)| < d := by
    calc
      _ ≤ |rationalTime (ratApprox y p)-(y : ℝ)| + |(y : ℝ)-rationalTime (ratApprox t p)| :=
        abs_sub_le _ _ _
      _ ≤ |rationalTime (ratApprox y p)-(y : ℝ)| +
          (|(y : ℝ)-(t : ℝ)| + |(t : ℝ)-rationalTime (ratApprox t p)|) :=
        add_le_add_left (abs_sub_le _ _ _) _
      _ < d := by rw [abs_sub_comm (t : ℝ)]; linarith
  exact hk (ratApprox y p) (ratApprox t p) ⟨hyM p, htM p, hclose⟩

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsFiniteMeasure ν]

def modifiedOriginalProcess (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) (t : ℝ≥0) (ω : Ω) : ℝ :=
  extendRational (fun q ↦ originalRationalSample μ G b H q ω) t

theorem measurable_modifiedOriginalProcess (G : NormalSeed (I := I) μ)
    (b : HilbertBasis I ℝ WhiteChannels) (H : PositiveHurst) (t : ℝ≥0) :
    Measurable (modifiedOriginalProcess μ G b H t) :=
  (measurable_extendRational t).comp (measurable_pi_iff.mpr
    (fun q ↦ measurable_originalRationalSample μ G b H q))

theorem ae_continuous_modifiedOriginalProcess [IsCountablyGenerated (atTop : Filter (Finset I))]
    (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    ∀ᵐ ω ∂μ, Continuous (fun t ↦ modifiedOriginalProcess μ G b H t ω) :=
  (originalRationalSample_regular μ ν G b H R).mono
    (fun ω hω ↦ continuous_extendRational hω)

lemma originalProcess_tendsto_ratApprox (G : NormalSeed (I := I) μ)
    (b : HilbertBasis I ℝ WhiteChannels) (H : PositiveHurst) (t : ℝ≥0) :
    Tendsto (fun n ↦ originalProcess μ G b H (rationalTime (ratApprox t n)))
      atTop (𝓝 (originalProcess μ G b H (t : ℝ))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hpos : 0 < 2*H.h := mul_pos zero_lt_two H.hpos
  have hu : Tendsto (fun n ↦ |(t : ℝ) - rationalTime (ratApprox t n)|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using
      ((tendsto_const_nhds (x := (t : ℝ))).sub (ratApprox_tendsto t)).abs
  have hv : Tendsto (fun n ↦ |(t : ℝ) - rationalTime (ratApprox t n)| ^ (2*H.h))
      atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hpos.ne'] using
      ((Real.continuousAt_rpow_const 0 (2*H.h) (Or.inr hpos.le)).tendsto.comp hu)
  have hg := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hv
  have hnorm (n : ℕ) : ‖originalProcess μ G b H (rationalTime (ratApprox t n)) -
        originalProcess μ G b H (t : ℝ)‖ =
       Real.sqrt (|(t : ℝ)-rationalTime (ratApprox t n)|^(2*H.h)) := by
    unfold originalProcess
    rw [← map_sub, LinearIsometry.norm_map]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
      (congrArg Real.sqrt (originalKernel_increment_sq H (rationalTime_nonneg (ratApprox t n)) t.2))
  simp_rw [hnorm]
  simpa only [Function.comp_apply, Real.sqrt_zero] using hg

theorem modifiedOriginalProcess_ae_eq [IsCountablyGenerated (atTop : Filter (Finset I))]
    (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) (t : ℝ≥0) :
    modifiedOriginalProcess μ G b H t =ᵐ[μ] originalProcess μ G b H (t : ℝ) := by
  have hP := tendstoInMeasure_of_tendsto_Lp (originalProcess_tendsto_ratApprox μ G b H t)
  have hQ : TendstoInMeasure μ (fun n ↦ originalRationalSample μ G b H (ratApprox t n))
      atTop (originalProcess μ G b H (t : ℝ)) :=
    TendstoInMeasure.congr_left (fun n ↦ (ae_originalRationalSample μ G b H (ratApprox t n)).symm) hP
  have hAE : ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ originalRationalSample μ G b H (ratApprox t n) ω) atTop
      (𝓝 (modifiedOriginalProcess μ G b H t ω)) :=
    (originalRationalSample_regular μ ν G b H R).mono
      (fun ω hω ↦ extendRational_tendsto hω t)
  have hM := tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_originalRationalSample μ G b H (ratApprox t n)).aestronglyMeasurable)
    hAE
  exact tendstoInMeasure_ae_unique hM hQ

#print axioms continuous_extendRational
#print axioms ae_continuous_modifiedOriginalProcess
#print axioms modifiedOriginalProcess_ae_eq

end PositiveHurstFBM
