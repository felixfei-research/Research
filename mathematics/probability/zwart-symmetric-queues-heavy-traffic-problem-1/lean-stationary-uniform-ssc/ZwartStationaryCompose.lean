import ZwartPhysicalInterfaces
open Finset Set MeasureTheory Filter Topology
open scoped ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

theorem concentration_mesh_decay (r W : ℕ → ℝ) (G : ℕ → Finset ℝ)
    {a c D : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hD : 0 ≤ D) (hr : Tendsto r atTop atTop)
    (hG : ∀ᶠ n in atTop, ((G n).card : ℝ) ≤ c*r n)
    (hW : ∀ᶠ n in atTop, a*Real.sqrt (r n) ≤ W n) :
    Tendsto (fun n => ((G n).card : ℝ≥0∞)*ENNReal.ofReal (D*Real.exp (-W n))) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => ENNReal.ofReal (c*D*(24/a^4)*(r n)⁻¹)) atTop (𝓝 0) := by
    have hr' := hr.inv_tendsto_atTop.const_mul (c*D*(24/a^4))
    simpa using (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hr')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ)),hG,hW] with n hnr hnG hnW
    have hx : 0 < a*Real.sqrt (r n) := mul_pos ha (Real.sqrt_pos.2 hnr)
    have he : Real.exp (-(a*Real.sqrt (r n))) ≤ 24/(a*Real.sqrt (r n))^4 := by
      rw [Real.exp_neg, inv_eq_one_div, show (24:ℝ)/(a*Real.sqrt (r n))^4 =
        1 / ((a*Real.sqrt (r n))^4/24) by field_simp]
      apply one_div_le_one_div_of_le (by positivity)
      simpa using Real.pow_div_factorial_le_exp (x := _) hx.le 4
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hm := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (neg_le_neg hnW)).trans he) hD
    calc
      _ ≤ (c*r n)*(D*(24/(a*Real.sqrt (r n))^4)) := mul_le_mul hnG hm (by positivity) (by positivity)
      _ = _ := by
        rw [mul_pow, show Real.sqrt (r n)^4 = (r n)^2 by
          rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hnr.le]]
        field_simp [hnr.ne', ha.ne'] <;> ring

theorem stationary_queue_tight_from_kelly_hoeffding
    (μ : ℕ → Measure Ω) (X : ℕ → Ω → Trace I) (T T' r : ℕ → ℝ)
    {e a : ℝ} (he : 0 < e) (ha : 0 < a) (hr : Tendsto r atTop atTop)
    (grid : ℕ → Finset ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hcard : ∀ᶠ n in atTop, ((grid n).card : ℝ) ≤ c*r n)
    (hk : ∀ᶠ n in atTop, ∀ s ∈ grid n,
      μ n {x | ⌊r n⌋₊ ≤ ((X n x).active s).card ∧
        (X n x).workload s < e*((X n x).active s).card/2} ≤
      ENNReal.ofReal (Real.exp (-a*(⌊r n⌋₊ : ℝ))))
    (hW : ∀ η > 0, ∃ w ≥ 0, ∀ᶠ n in atTop,
      μ n {x | ∃ t ∈ Set.Icc 0 (T' n), w*r n < (X n x).workload t} ≤ ENNReal.ofReal η)
    (hA : ∀ η > 0, ∃ A ≥ 0, ∃ good : ℕ → Ω → Prop, ∀ᶠ n in atTop,
      μ n {x | ¬ good n x} ≤ ENNReal.ofReal η ∧
      ∀ x, good n x → ∀ t ∈ Set.Icc 0 (T n),
        ∃ s ∈ grid n, s ∈ Set.Icc 0 (T' n) ∧ s ≤ t ∧
        (((X n x).arrivals s t).card : ℝ) ≤ A*r n) :
    ∀ η > 0, ∃ M : ℕ → ℕ, ∃ c > 0, ∀ᶠ n in atTop,
      (M n : ℝ) ≤ c*r n ∧ μ n {x | ¬ capped (X n x) (T n) (M n)} ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨w,hw,hWo⟩ := hW (η/4) (by positivity)
  obtain ⟨A,hApos,good,hAo⟩ := hA (η/4) (by positivity)
  let d := 1+2*w/e+A
  let M (n : ℕ) := ⌈d*r n⌉₊
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨M,d+1,by positivity,?_⟩
  have hfloor : ∀ᶠ n in atTop, (a/2)*Real.sqrt (r n) ≤ a*(⌊r n⌋₊ : ℝ) := by
    filter_upwards [hr.eventually (eventually_ge_atTop (2:ℝ))] with n hn
    have hsq := Real.sq_sqrt (show 0 ≤ r n by linarith)
    have hs : Real.sqrt (r n) ≤ r n := by
      have h := Real.sqrt_nonneg (r n)
      nlinarith [sq_nonneg (Real.sqrt (r n)-1)]
    have hf := Nat.lt_floor_add_one (r n)
    nlinarith [mul_le_mul_of_nonneg_left hs ha.le,
      mul_le_mul_of_nonneg_left (show r n ≤ 2*(⌊r n⌋₊ : ℝ) by linarith) ha.le]
  have hl := concentration_mesh_decay r (fun n => a*(⌊r n⌋₊ : ℝ)) grid
    (show 0 < a/2 by positivity) hc (show 0 ≤ (1:ℝ) by norm_num) hr hcard hfloor
  have hl' := ENNReal.tendsto_nhds_zero.1 hl (ENNReal.ofReal (η/4))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hr.eventually (eventually_ge_atTop (2:ℝ)), hk,hWo,hAo,hl'] with n hn hk' hw' ha' hs'
  constructor
  · have hh := Nat.ceil_lt_add_one (mul_nonneg hd (show 0 ≤ r n by linarith))
    dsimp [M]
    nlinarith
  · have hM : (⌊r n⌋₊:ℝ)+2*(w*r n)/e+A*r n ≤ M n := by
      refine le_trans ?_ (Nat.le_ceil (d*r n))
      have hf := Nat.floor_le (show 0 ≤ r n by linarith)
      dsimp [d]
      rw [show 2*(w*r n)/e = (2*w/e)*r n by ring]
      linarith
    have hp := actual_queue_cap_bound (μ n) (X n) ⌊r n⌋₊ (M n) (grid n)
      he (show 0 ≤ w*r n by positivity) hM (good n) ha'.2 hw' ha'.1 hk'
    refine hp.trans ?_
    simp only [neg_mul]
    simp only [one_mul] at hs'
    refine (add_le_add_left hs' _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ η/4) (by positivity : 0 ≤ η/4),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ η/4+η/4) (by positivity : 0 ≤ η/4)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
end ZwartStationary
