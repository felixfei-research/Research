import BrownianSpanCountMoment
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace BrownianSpan
variable {Ω : Type*} [MeasurableSpace Ω]

theorem eventual_candidate_count (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω→ℝ→ℝ)
    (hB : ∀ x, ContinuousOn (B x) timeUnit)
    (hU : ∀ h : Lag, Measurable (fun x => upperInc (B x) h))
    (hL : ∀ h : Lag, Measurable (fun x => lowerInc (B x) h))
    {a s q : ℝ} (ha : 0<a) (hs : 0≤s) (hq : 0<q) (hr : 2*s<q) :
    ∀ᵐ x ∂μ.prod (gaussianReal 0 1), ∀ᶠ n in atTop,
      ((endpointCandidates (addBridge B x) a (s^n) n).card:ℝ) < q^n := by
  let ν := μ.prod (gaussianReal 0 1)
  let K := 8*gaussianCeiling/a
  let A (n : ℕ) := {x | ENNReal.ofReal (q^n) ≤ dyadCount B a (s^n) n x}
  have hK : 0≤K := by dsimp [K,gaussianCeiling]; positivity
  have hb (n) : ν (A n) ≤ ENNReal.ofReal (K*(2*s/q)^n) := by
    have hm := dyad_count_moment μ B hB hU hL ha (pow_nonneg hs n) n
    have hqpow : 0<q^n := pow_pos hq n
    have hqnn : ENNReal.ofReal (q^n) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hqpow)
    have hh := (mul_meas_ge_le_lintegral₀ hm.1.aemeasurable (ENNReal.ofReal (q^n))).trans hm.2
    change ENNReal.ofReal (q^n)*ν (A n) ≤ ENNReal.ofReal (K*(2^n*s^n)) at hh
    rw [mul_comm] at hh
    have hd := (ENNReal.le_div_iff_mul_le (Or.inl hqnn) (Or.inl ENNReal.ofReal_ne_top)).2 hh
    rw [← ENNReal.ofReal_div_of_pos hqpow] at hd
    refine hd.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [div_pow,mul_pow]
    ring
  have hgeo : Summable (fun n : ℕ => K*(2*s/q)^n) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hq).2 hr)).mul_left _
  have hfin : ∑' n, ν (A n) ≠ ⊤ :=
    ((ENNReal.tsum_le_tsum hb).trans_lt hgeo.tsum_ofReal_lt_top).ne
  filter_upwards [ae_eventually_notMem hfin] with x hx
  filter_upwards [hx] with n hn
  have hc : dyadCount B a (s^n) n x = ENNReal.ofReal
      ((endpointCandidates (addBridge B x) a (s^n) n).card:ℝ) := by
    simp [dyadCount]
  change ¬ ENNReal.ofReal (q^n) ≤ dyadCount B a (s^n) n x at hn
  rw [hc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hn
  exact lt_of_not_ge hn
end BrownianSpan
