import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Literal critical small-ball row: a capped power law with actual
distance, dyadic annuli integrated under the physical normalized
Lebesgue restriction. At every outer scale the exponent is the
dimension, so dyadic mass growth cancels the kernel decay exactly.
Neither a Gaussian conditional bound nor a final range theorem is
asserted in this module. -/

open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalRange

noncomputable section

section MetricRows

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]
  [BorelSpace T] [SecondCountableTopology T]

def criticalSmallBallKernel (N : ℕ) (a : ℝ) (x y : T) : ℝ≥0∞ :=
  if dist y x = 0 then 1 else ENNReal.ofReal (min 1 (a/(dist y x)^N))

theorem criticalSmallBallKernel_measurable (N : ℕ) (a : ℝ) :
    Measurable (Function.uncurry (criticalSmallBallKernel N a : T → T → ℝ≥0∞)) := by
  have hr : Measurable (fun p : T×T => dist p.2 p.1) := measurable_snd.dist measurable_fst
  have h0 : MeasurableSet {p : T×T | dist p.2 p.1 = 0} :=
    measurableSet_eq_fun hr measurable_const
  have hM : Measurable (fun p : T×T => ENNReal.ofReal (min 1 (a/(dist p.2 p.1)^N))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_const.div (hr.pow_const N)))
  change Measurable (fun p : T×T => if dist p.2 p.1 = 0 then (1:ℝ≥0∞)
    else ENNReal.ofReal (min 1 (a/(dist p.2 p.1)^N)))
  exact Measurable.ite h0 measurable_const hM

private theorem critical_kernel_le_one (N : ℕ) (a : ℝ) (x y : T) :
    criticalSmallBallKernel N a x y ≤ 1 := by
  unfold criticalSmallBallKernel
  split_ifs
  · exact le_rfl
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

private theorem critical_kernel_of_dist_ge (N : ℕ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    {x y : T} (hd : r ≤ dist y x) :
    criticalSmallBallKernel N a x y ≤ ENNReal.ofReal (a/r^N) := by
  have hpos : 0 < dist y x := hr.trans_le hd
  unfold criticalSmallBallKernel
  rw [if_neg hpos.ne']
  apply ENNReal.ofReal_le_ofReal
  exact (min_le_right _ _).trans
    (div_le_div_of_nonneg_left ha (pow_pos hr N) (pow_le_pow_left₀ hr.le hd N))

/-- The genuine product kernel has a row bound with only one charge
per shell, plus the inner disk and one outer tail, without a supplied
radial integral. -/
theorem critical_row_dyadic (N : ℕ) (ν : Measure T) [IsProbabilityMeasure ν]
    (V : ℝ≥0∞) (hV : ∀ x : T, ∀ r : ℝ, 0 ≤ r →
      ν (closedBall x r) ≤ V*ENNReal.ofReal (r^N))
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : 1 ≤ (2:ℝ)^n*δ) (x : T) :
    (∫⁻ y, criticalSmallBallKernel N (δ^N) x y ∂ν) ≤
      V*ENNReal.ofReal (δ^N) +
        (n:ℝ≥0∞)*(V*ENNReal.ofReal ((2:ℝ)^N * δ^N)) + ENNReal.ofReal (δ^N) := by
  let R (j : ℕ) : ℝ := (2:ℝ)^j * δ
  let B (j : ℕ) : Set T := closedBall x (R j)
  let K := criticalSmallBallKernel N (δ^N) x
  let b := V*ENNReal.ofReal (δ^N)
  let c := V*ENNReal.ofReal ((2:ℝ)^N*δ^N)
  have hR (j : ℕ) : 0 < R j := mul_pos (by positivity) hδ
  have hRS (j : ℕ) : R (j+1)=2*R j := by simp only [R,pow_succ];ring
  have hm (j : ℕ) : MeasurableSet (B j) := isClosed_closedBall.measurableSet
  have hsub (j : ℕ) : B j ⊆ B (j+1) := by
    apply closedBall_subset_closedBall
    rw [hRS]
    linarith only [hR j]
  have h0 : (∫⁻ y in B 0, K y ∂ν) ≤ b := by
    calc
      _ ≤ ∫⁻ _ in B 0, (1:ℝ≥0∞) ∂ν :=
        setLIntegral_mono measurable_const (fun y _ => critical_kernel_le_one N (δ^N) x y)
      _ = ν (B 0) := by rw [setLIntegral_const,one_mul]
      _ ≤ _ := by
        simpa only [B,R,pow_zero,one_mul,b] using (hV x δ hδ.le)
  have hShell (j : ℕ) : (∫⁻ y in B (j+1) \ B j, K y ∂ν) ≤ c := by
    let u : ℝ := δ^N/(R j)^N
    have hu : 0 ≤ u := div_nonneg (pow_nonneg hδ.le _) (pow_nonneg (hR j).le _)
    have hmass : ν (B (j+1) \ B j) ≤ V*ENNReal.ofReal ((R (j+1))^N) :=
      (measure_mono Set.diff_subset).trans (hV x _ (hR (j+1)).le)
    have hgain : u*(R (j+1))^N = (2:ℝ)^N * δ^N := by
      calc
        _ = (2:ℝ)^N * (u*(R j)^N) := by
          rw [hRS j,mul_pow (2:ℝ) (R j) N]
          ac_rfl
        _ = _ := by
          have hcancel : u*(R j)^N = δ^N := div_mul_cancel₀ _ (pow_pos (hR j) _).ne'
          rw [hcancel]
    calc
      _ ≤ ∫⁻ _ in B (j+1) \ B j, ENNReal.ofReal u ∂ν := by
        refine setLIntegral_mono measurable_const (fun y hy => ?_)
        have hdy : R j ≤ dist y x := le_of_lt (lt_of_not_ge (show ¬dist y x ≤ R j from hy.2))
        exact critical_kernel_of_dist_ge N (pow_nonneg hδ.le _) (hR j) hdy
      _ = ENNReal.ofReal u * ν (B (j+1) \ B j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal u * (V*ENNReal.ofReal ((R (j+1))^N)) := mul_le_mul_left' hmass _
      _ = c := by
        rw [mul_left_comm,← ENNReal.ofReal_mul hu,hgain]
  have hInner (j : ℕ) : (∫⁻ y in B j, K y ∂ν) ≤ b+(j:ℝ≥0∞)*c := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
        have hs := lintegral_inter_add_diff (μ := ν) K (B (j+1)) (hm j)
        rw [Set.inter_eq_right.mpr (hsub j)] at hs
        calc
          _ = (∫⁻ y in B j, K y ∂ν) + ∫⁻ y in B (j+1) \ B j, K y ∂ν := hs.symm
          _ ≤ (b+(j:ℝ≥0∞)*c)+c := add_le_add ih (hShell j)
          _ = _ := by simp only [Nat.cast_succ,add_mul,one_mul,add_assoc]
  have hTail : (∫⁻ y in (B n)ᶜ, K y ∂ν) ≤ ENNReal.ofReal (δ^N) := by
    calc
      _ ≤ ∫⁻ _ in (B n)ᶜ, ENNReal.ofReal (δ^N) ∂ν := by
        refine setLIntegral_mono measurable_const (fun y hy => ?_)
        have hdy : (1:ℝ) ≤ dist y x :=
          hn.trans (le_of_lt (lt_of_not_ge (show ¬dist y x ≤ R n from hy)))
        simpa only [one_pow,div_one] using
          critical_kernel_of_dist_ge N (pow_nonneg hδ.le N) zero_lt_one hdy
      _ = ENNReal.ofReal (δ^N) * ν ((B n)ᶜ) := setLIntegral_const _ _
      _ ≤ _ := by
        have ha : ν ((B n)ᶜ) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        simpa only [mul_one] using mul_le_mul_left' ha (ENNReal.ofReal (δ^N))
  calc
    _ = (∫⁻ y in B n, K y ∂ν) + ∫⁻ y in (B n)ᶜ, K y ∂ν :=
      (lintegral_add_compl (μ := ν) K (hm n)).symm
    _ ≤ _ := add_le_add (hInner n) hTail

/-- Quantitative choice of the number of annuli. The radial logarithm
comes from the actual shell count, not from a moment hypothesis. -/
theorem critical_row_logarithm (N : ℕ) (ν : Measure T) [IsProbabilityMeasure ν]
    (V : ℝ≥0∞) (hV : ∀ x : T, ∀ r : ℝ, 0 ≤ r →
      ν (closedBall x r) ≤ V*ENNReal.ofReal (r^N))
    (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (x : T) :
    (∫⁻ y, criticalSmallBallKernel N (δ^N) x y ∂ν) ≤
      V*ENNReal.ofReal (δ^N) +
        ENNReal.ofReal (Real.log (1/δ)/Real.log 2+1)*
          (V*ENNReal.ofReal ((2:ℝ)^N * δ^N)) + ENNReal.ofReal (δ^N) := by
  let a : ℝ := Real.log (1/δ)/Real.log 2
  let n : ℕ := ⌈a⌉₊
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv : (1:ℝ) ≤ 1/δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hδ₁)
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg hinv) h₂.le
  have hc : a ≤ (n:ℝ) := Nat.le_ceil a
  have hlog : Real.log (1/δ) ≤ Real.log ((2:ℝ)^n) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ h₂).mp hc
  have h2p : 0 < (2:ℝ)^n := by positivity
  have hn : (1:ℝ) ≤ (2:ℝ)^n*δ :=
    (div_le_iff₀ hδ).mp ((Real.log_le_log_iff (one_div_pos.mpr hδ) h2p).mp hlog)
  have hnc : (n:ℝ≥0∞) ≤ ENNReal.ofReal (a+1) := by
    rw [← ENNReal.ofReal_natCast n]
    exact ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one ha).le
  refine (critical_row_dyadic N ν V hV δ hδ n hn x).trans ?_
  exact add_le_add_right (add_le_add_left (mul_le_mul_right' hnc _) _) _

end MetricRows

abbrev ParameterEuclidean (N : ℕ) := EuclideanSpace ℝ (Fin N)

def normalizedParameterVolume {N : ℕ} (J : Set (ParameterEuclidean N)) :
    Measure (ParameterEuclidean N) :=
  (volume J)⁻¹ • volume.restrict J

theorem normalizedParameterVolume_probability {N : ℕ} (J : Set (ParameterEuclidean N))
    (hJ₀ : (volume : Measure (ParameterEuclidean N)) J ≠ 0)
    (hJt : (volume : Measure (ParameterEuclidean N)) J ≠ ∞) :
    IsProbabilityMeasure (normalizedParameterVolume J) where
  measure_univ := by
    rw [normalizedParameterVolume,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hJ₀ hJt

def parameterVolumeBallConstant {N : ℕ} (J : Set (ParameterEuclidean N)) : ℝ≥0∞ :=
  (volume J)⁻¹ * volume (ball (0:ParameterEuclidean N) 1)

theorem normalizedParameterVolume_ball_growth {N : ℕ} (J : Set (ParameterEuclidean N))
    (x : ParameterEuclidean N) (r : ℝ) (hr : 0 ≤ r) :
    normalizedParameterVolume J (closedBall x r) ≤
      parameterVolumeBallConstant J * ENNReal.ofReal (r^N) := by
  rw [normalizedParameterVolume,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply isClosed_closedBall.measurableSet]
  calc
    _ ≤ (volume J)⁻¹ * volume (closedBall x r) :=
      mul_le_mul_left' (measure_mono inter_subset_left) _
    _ = _ := by
      rw [Measure.addHaar_closedBall volume x hr,finrank_euclideanSpace_fin]
      unfold parameterVolumeBallConstant
      ac_rfl

/-- The exact Lebesgue-restriction version used for the parameter cube.
The positive finite normalization is explicit. -/
theorem critical_normalized_volume_row {N : ℕ} (J : Set (ParameterEuclidean N))
    (hJ₀ : (volume : Measure (ParameterEuclidean N)) J ≠ 0)
    (hJt : (volume : Measure (ParameterEuclidean N)) J ≠ ∞)
    (δ : ℝ) (hd : 0 < δ) (hle : δ ≤ 1) (x : ParameterEuclidean N) :
    (∫⁻ y, criticalSmallBallKernel N (δ^N) x y ∂normalizedParameterVolume J) ≤
      parameterVolumeBallConstant J * ENNReal.ofReal (δ^N) +
        ENNReal.ofReal (Real.log (1/δ)/Real.log 2+1)*
          (parameterVolumeBallConstant J*ENNReal.ofReal ((2:ℝ)^N * δ^N)) +
        ENNReal.ofReal (δ^N) := by
  letI : IsProbabilityMeasure (normalizedParameterVolume J) := normalizedParameterVolume_probability J hJ₀ hJt
  exact critical_row_logarithm N (normalizedParameterVolume J) (parameterVolumeBallConstant J)
    (normalizedParameterVolume_ball_growth J) δ hd hle x

end
end CriticalRange
