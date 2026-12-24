import EHZScalarPiconeIntervalEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

open scoped NNReal

open Set MeasureTheory Filter
open scoped Topology

namespace EHZQuarterTurn

private theorem piconeLambda_zero : piconeLambda 0 = 1 := by
  simp [piconeLambda, Real.pi_ne_zero]

private theorem piconeLambda_continuousAt_zero : ContinuousAt piconeLambda 0 := by
  exact continuous_const.continuousAt.div
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
    (by simpa only [mul_zero, add_zero] using Real.pi_ne_zero)

private theorem piconeLogDerivative_continuousAt_zero {t : ℝ} (hs : Real.sin t ≠ 0) :
    ContinuousAt (fun e => piconeLogDerivative e t) 0 := by
  have hA : ContinuousAt (fun e => piconeAngle e t) 0 :=
    piconeLambda_continuousAt_zero.mul
      ((continuous_const.add continuous_id).continuousAt)
  have hpos : Real.sin (piconeAngle 0 t) ≠ 0 := by
    simpa only [piconeAngle, piconeLambda_zero, add_zero, one_mul] using hs
  exact (piconeLambda_continuousAt_zero.mul (Real.continuous_cos.continuousAt.comp hA)).div
    (Real.continuous_sin.continuousAt.comp hA) hpos

private theorem piconeLogDerivative_zero (t : ℝ) :
    piconeLogDerivative 0 t = Real.cos t / Real.sin t := by
  simp only [piconeLogDerivative, piconeAngle, piconeLambda_zero, add_zero, one_mul]

/-- On each compact subinterval strictly inside the Dirichlet interval, all
positive shifted-sine logarithmic derivatives have a common bound. The
bound follows from one fixed compact angular interval, not from a bound
at endpoints where the limiting cotangent is singular. -/
private theorem piconeLogDerivative_locally_uniform
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < Real.pi) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ e > 0, ∀ t ∈ Icc x y, |piconeLogDerivative e t| ≤ B := by
  let u : ℝ := min x (Real.pi / 2)
  let v : ℝ := max y (Real.pi / 2)
  have huv : u ≤ v := (min_le_left _ _).trans (hxy.trans (le_max_left _ _))
  have hu : 0 < u := lt_min hx (half_pos Real.pi_pos)
  have hv : v < Real.pi := max_lt hy (half_lt_self Real.pi_pos)
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc u v).Nonempty from ⟨u, le_rfl, huv⟩) Real.continuous_sin.continuousOn
  let m : ℝ := Real.sin z
  have hm : 0 < m := Real.sin_pos_of_pos_of_lt_pi (hu.trans_le hz.1) (hz.2.trans_lt hv)
  refine ⟨1 / m, (div_pos zero_lt_one hm).le, ?_⟩
  intro e he t ht
  let L := piconeLambda e
  have hL : 0 < L := piconeLambda_pos he
  have hL1 : L ≤ 1 := piconeLambda_le_one he
  have hL0 : 0 ≤ 1 - L := sub_nonneg.mpr hL1
  have hAng : piconeAngle e t ∈ Icc u v := by
    rw [piconeAngle_convex_combination he]
    constructor
    · calc
        u = L * u + (1 - L) * u := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans ht.1) hL.le)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hL0)
    · calc
        L * t + (1 - L) * (Real.pi / 2) ≤ L * v + (1 - L) * v :=
          add_le_add (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left _ _)) hL.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hL0)
        _ = v := by ring
  have hsm : m ≤ Real.sin (piconeAngle e t) :=
    (Filter.eventually_principal.mp hmin) _ hAng
  have hs : 0 < Real.sin (piconeAngle e t) := hm.trans_le hsm
  dsimp only [piconeLogDerivative]
  rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hs]
  calc
    L * |Real.cos (piconeAngle e t)| / Real.sin (piconeAngle e t) ≤
        1 / Real.sin (piconeAngle e t) := by
      have hmul : L * |Real.cos (piconeAngle e t)| ≤ L := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (piconeAngle e t)) hL.le
      exact div_le_div_of_nonneg_right (hmul.trans hL1) hs.le
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hm hsm

/-- The sharp Dirichlet comparison and its equality case for the same
nonsmooth function. There is no regularization of the input derivative. -/
theorem lipschitz_dirichlet_sharp_wirtinger_pi (f g : ℝ → ℝ) (L : ℝ≥0) (D : ℝ)
    (hf : LipschitzWith L f) (hf0 : f 0 = 0) (hfπ : f Real.pi = 0)
    (hgm : Measurable g) (hgb : ∀ t, |g t| ≤ D)
    (hfd : ∀ᵐ t ∂volume, HasDerivAt f (g t) t) :
    let V := ∫ t in (0 : ℝ)..Real.pi, f t ^ 2
    let E := ∫ t in (0 : ℝ)..Real.pi, g t ^ 2
    V ≤ E ∧ (V = E → ∃ c : ℝ, ∀ t ∈ Icc 0 Real.pi, f t = c * Real.sin t) := by
  let V : ℝ := ∫ t in (0 : ℝ)..Real.pi, f t ^ 2
  let E : ℝ := ∫ t in (0 : ℝ)..Real.pi, g t ^ 2
  let R : ℝ → ℝ → ℝ := fun e t => (g t - f t * piconeLogDerivative e t) ^ 2
  have hD : 0 ≤ D := (abs_nonneg (g 0)).trans (hgb 0)
  have hε : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have hlimL : Tendsto piconeLambda (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [piconeLambda_zero] using
      (show Tendsto piconeLambda (𝓝[>] (0 : ℝ)) (𝓝 (piconeLambda 0)) from
        piconeLambda_continuousAt_zero.continuousWithinAt)
  have hlimDef : Tendsto (fun e => E - piconeLambda e ^ 2 * V)
      (𝓝[>] (0 : ℝ)) (𝓝 (E - V)) := by
    simpa only [one_pow, one_mul] using
      tendsto_const_nhds.sub ((hlimL.pow 2).mul_const V)
  have hnon : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 ≤ E - piconeLambda e ^ 2 * V := by
    filter_upwards [hε] with e he
    rw [← (picone_shifted_sine_exact_residual f g L D e he hf hf0 hfπ hgm hgb hfd).2]
    exact intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
      (fun t => sq_nonneg _)
  have hmain : V ≤ E := sub_nonneg.mp (ge_of_tendsto hlimDef hnon)
  refine ⟨hmain, fun hVE => ?_⟩
  have hsm (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hRmeas (e : ℝ) : Measurable (R e) :=
    ((hgm.sub (hf.continuous.measurable.mul (measurable_piconeLogDerivative e)))).pow_const 2
  have hRnon (e t : ℝ) : 0 ≤ R e t := sq_nonneg _
  have hlocal {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < Real.pi) :
      f x / Real.sin x = f y / Real.sin y := by
    obtain ⟨B, hB, hb⟩ := piconeLogDerivative_locally_uniform hx hxy hy
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous.continuousOn : ContinuousOn f (Icc x y))
    have hM0 : 0 ≤ M := (norm_nonneg (f x)).trans (hM x ⟨le_rfl, hxy⟩)
    let μ : Measure ℝ := volume.restrict (Ioc x y)
    letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hmem : ∀ᵐ t ∂μ, t ∈ Ioc x y := ae_restrict_mem measurableSet_Ioc
    have hlocalBound : ∃ C : ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂μ, ‖R e t‖ ≤ C := by
      refine ⟨(D + M * B) ^ 2, ?_⟩
      filter_upwards [hε] with e he
      filter_upwards [hmem] with t ht
      have ht' : t ∈ Icc x y := Ioc_subset_Icc_self ht
      have hle : |g t - f t * piconeLogDerivative e t| ≤ D + M * B := by
        calc
          _ ≤ |g t| + |f t * piconeLogDerivative e t| := abs_sub _ _
          _ ≤ _ := by
            rw [abs_mul]
            exact add_le_add (hgb t) (mul_le_mul
              (by simpa only [Real.norm_eq_abs] using hM t ht') (hb e he t ht')
              (abs_nonneg _) hM0)
      change ‖(g t - f t * piconeLogDerivative e t) ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg (g t - f t * piconeLogDerivative e t)) hle 2
    have hloclim : ∀ᵐ t ∂μ, Tendsto (fun e => R e t) (𝓝[>] (0 : ℝ)) (𝓝 (R 0 t)) := by
      filter_upwards [hmem] with t ht
      have ht' : t ∈ Ioo (0 : ℝ) Real.pi :=
        ⟨hx.trans ht.1, ht.2.trans_lt hy⟩
      have hct := piconeLogDerivative_continuousAt_zero (hsm t ht').ne'
      exact ((continuousAt_const.sub (continuousAt_const.mul hct)).pow 2).continuousWithinAt
    have hlimInt : Tendsto (fun e => ∫ t, R e t ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t, R 0 t ∂μ)) :=
      tendsto_integral_filter_of_norm_le_const
        (Eventually.of_forall (fun e => (hRmeas e).aestronglyMeasurable))
        hlocalBound hloclim
    have hle (e : ℝ) (he : 0 < e) : (∫ t, R e t ∂μ) ≤ E - piconeLambda e ^ 2 * V := by
      obtain ⟨hie, heq⟩ := picone_shifted_sine_exact_residual f g L D e he
        hf hf0 hfπ hgm hgb hfd
      change (∫ t in Ioc x y, R e t) ≤ _
      rw [← intervalIntegral.integral_of_le hxy, ← heq]
      exact intervalIntegral.integral_mono_interval hx.le hxy hy.le
        (Eventually.of_forall (hRnon e)) hie
    have hupperZero : (∫ t, R 0 t ∂μ) ≤ E - V :=
      le_of_tendsto_of_tendsto hlimInt hlimDef (hε.mono hle)
    have hz : (∫ t, R 0 t ∂μ) = 0 := by
      have hVE' : V = E := hVE
      rw [hVE', sub_self] at hupperZero
      exact le_antisymm hupperZero (integral_nonneg (hRnon 0))
    have hQ0 (t : ℝ) (ht : t ∈ Ioc x y) : |piconeLogDerivative 0 t| ≤ B := by
      have ht' : t ∈ Ioo (0 : ℝ) Real.pi := ⟨hx.trans ht.1, ht.2.trans_lt hy⟩
      have hC := (piconeLogDerivative_continuousAt_zero (hsm t ht').ne').abs
      exact le_of_tendsto hC.continuousWithinAt
        (hε.mono (fun e he => hb e he t (Ioc_subset_Icc_self ht)))
    have hR0i : Integrable (R 0) μ := by
      apply Integrable.of_bound (hRmeas 0).aestronglyMeasurable ((D + M * B) ^ 2)
      filter_upwards [hmem] with t ht
      have hle : |g t - f t * piconeLogDerivative 0 t| ≤ D + M * B := by
        calc
          _ ≤ |g t| + |f t * piconeLogDerivative 0 t| := abs_sub _ _
          _ ≤ _ := by
            rw [abs_mul]
            exact add_le_add (hgb t) (mul_le_mul
              (by simpa only [Real.norm_eq_abs] using hM t (Ioc_subset_Icc_self ht))
              (hQ0 t ht) (abs_nonneg _) hM0)
      change ‖(g t - f t * piconeLogDerivative 0 t) ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg (g t - f t * piconeLogDerivative 0 t)) hle 2
    have hzeroAE : R 0 =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (hRnon 0) hR0i).mp hz
    let Q : ℝ → ℝ := fun t => f t / Real.sin t
    have hiSin (t : ℝ) (ht : t ∈ Icc x y) : Real.sin t ≠ 0 :=
      (hsm t ⟨hx.trans_le ht.1, ht.2.trans_lt hy⟩).ne'
    have hrecip (t : ℝ) (ht : t ∈ Icc x y) :
        HasDerivAt (fun z => 1 / Real.sin z)
          (-Real.cos t / Real.sin t ^ 2) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_sin t) (hiSin t ht)).congr_deriv ?_
      simp only [zero_mul, one_mul, zero_sub]
    have hrecipC : ContinuousOn (fun t => -Real.cos t / Real.sin t ^ 2) (Icc x y) :=
      Real.continuous_cos.continuousOn.neg.div (Real.continuous_sin.continuousOn.pow 2)
        (fun t ht => pow_ne_zero 2 (hiSin t ht))
    obtain ⟨Li, hLi⟩ := lipschitzOn_Icc_of_continuous_derivative hrecip hrecipC
    obtain ⟨LQ, hLQ⟩ := lipschitzOn_Icc_real_mul
      (hf.lipschitzOnWith : LipschitzOnWith L f (Icc x y)) hLi
    have hQL : LipschitzOnWith LQ Q (Icc x y) := by
      simpa only [Q, div_eq_mul_inv, one_mul] using hLQ
    have hμEq : (volume : Measure ℝ).restrict (Ioo x y) = μ :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    have hqd : ∀ᵐ t ∂(volume.restrict (Ioo x y)), HasDerivAt Q 0 t := by
      rw [hμEq]
      filter_upwards [ae_mono Measure.restrict_le_self hfd, hzeroAE, hmem] with t ht hz' hmt
      have hn := hiSin t (Ioc_subset_Icc_self hmt)
      have heq : g t * Real.sin t - f t * Real.cos t = 0 := by
        have he' : (g t - f t * (Real.cos t / Real.sin t)) ^ 2 = 0 := by
          simpa only [R, piconeLogDerivative_zero, Pi.zero_apply] using hz'
        have he'' : g t - f t * (Real.cos t / Real.sin t) = 0 := pow_eq_zero he'
        field_simp [hn] at he''
        nlinarith only [he'']
      refine (ht.div (Real.hasDerivAt_sin t) hn).congr_deriv ?_
      rw [heq, zero_div]
    obtain ⟨_, hqi⟩ := integral_eq_sub_of_lipschitzOn_Icc_ae_hasDerivAt
      hxy hQL (g := fun _ : ℝ => (0 : ℝ)) aestronglyMeasurable_const hqd
    have heq : 0 = Q y - Q x := by simpa only [intervalIntegral.integral_zero] using hqi
    exact (sub_eq_zero.mp heq.symm).symm
  let c := f (Real.pi / 2) / Real.sin (Real.pi / 2)
  have hm : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  refine ⟨c, fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · simp only [ht0, hf0, Real.sin_zero, mul_zero]
  by_cases htπ : t = Real.pi
  · simp only [htπ, hfπ, Real.sin_pi, mul_zero]
  have ht' : t ∈ Ioo (0 : ℝ) Real.pi := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htπ⟩
  have heq : f t / Real.sin t = c := by
    rcases le_total t (Real.pi / 2) with h | h
    · exact hlocal ht'.1 h hm.2
    · exact (hlocal hm.1 h ht'.2).symm
  exact (div_eq_iff (hsm t ht').ne').mp heq

#print axioms lipschitz_dirichlet_sharp_wirtinger_pi

end EHZQuarterTurn
