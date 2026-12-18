import CapGamma
open Set MeasureTheory Filter
open intervalIntegral
open scoped Topology
noncomputable section
namespace SphericalCap

-- A uniform lower bound on the window used in the denominator
-- of the tilted beta ratio. It does not require a gamma ratio bound.
theorem window_lower (n c : ℕ) (hn : 6 ≤ n) {x : ℝ}
    (hx : x ∈ Icc 2 3) : Real.exp (-6) ≤ scaledBeta c n x := by
  have hN : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hxN : x ≤ (n:ℝ) := by linarith [hx.2]
  have ht0 : 0 ≤ x/(n:ℝ) := div_nonneg hx0.le hpos.le
  have ht1 : x/(n:ℝ) ≤ 1/2 := (div_le_iff₀ hpos).2 (by linarith [hx.2])
  let b : ℝ := 1-x/(n:ℝ)
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hdiff : b⁻¹ - 1 ≤ 2*(x/(n:ℝ)) := by
    rw [inv_eq_one_div, div_sub_one hb.ne']
    apply (div_le_iff₀ hb).2
    change 1-(1-x/(n:ℝ)) ≤ 2*(x/(n:ℝ))*(1-x/(n:ℝ))
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hlog : -(2*(x/(n:ℝ))) ≤ Real.log b := by
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hl
    linarith
  have hmain : -(6:ℝ) ≤ (n:ℝ) * Real.log b := by
    have h := mul_le_mul_of_nonneg_left hlog hpos.le
    have he : (n:ℝ)*(-(2*(x/(n:ℝ)))) = -2*x := by field_simp
    rw [he] at h
    linarith [hx.2]
  rw [scaledBeta, indicator_of_mem (show x ∈ Ioc 0 (n:ℝ) from ⟨hx0,hxN⟩)]
  change Real.exp (-6) ≤ b^(n-c)
  calc
    _ ≤ Real.exp ((n:ℝ)*Real.log b) := Real.exp_le_exp.mpr hmain
    _ = b^n := by rw [Real.exp_nat_mul, Real.exp_log hb]
    _ ≤ b^(n-c) := pow_le_pow_of_le_one hb.le hb1 (by omega)

#print axioms window_lower

def tilted (c n : ℕ) (q x : ℝ) := scaledBeta c n x * x^q

theorem tilted_nonnegative (n c : ℕ) (q : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ tilted c n q x := by
  unfold tilted scaledBeta
  by_cases hm : x ∈ Ioc 0 (n:ℝ)
  · rw [indicator_of_mem hm]
    have hn : 0 < (n:ℝ) := hx.trans_le hm.2
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one hn).2 hm.2)) _) (Real.rpow_nonneg hx.le _)
  · simp [indicator_of_notMem hm]

theorem tilted_integrable (n c : ℕ) (q : ℝ) (hq : -1 < q) :
    IntegrableOn (tilted c n q) (Ioi 0) := by
  have he : tilted c n q =
      (Ioc 0 (n:ℝ)).indicator (fun x : ℝ => (1-x/n)^(n-c)*x^q) := by
    funext x
    by_cases hm : x ∈ Ioc 0 (n:ℝ) <;> simp [tilted,scaledBeta,hm]
  rw [he, IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, ← IntegrableOn,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ) ≤ n)]
  apply IntervalIntegrable.continuousOn_mul
  · exact intervalIntegrable_rpow' hq
  · apply Continuous.continuousOn
    fun_prop

-- Compare the two actual terms on disjoint scaled radial windows.
theorem tilted_large_window (c n : ℕ) (hn : 6 ≤ n) (q : ℝ) (hq : 0 ≤ q) :
    Real.exp (-6) * (2:ℝ)^q ≤ ∫ x in Ioi 0, tilted c n q x := by
  have hi := tilted_integrable n c q (by linarith)
  have hsub : Icc (2:ℝ) 3 ⊆ Ioi 0 := fun x hx => by
    have h := hx.1
    exact show 0 < x by linarith
  have hnon : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ tilted c n q x :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun _ hx => tilted_nonnegative n c q hx)
  calc
    _ = ∫ _x in Icc (2:ℝ) 3, Real.exp (-6) * (2:ℝ)^q := by norm_num [Real.volume_Icc]
    _ ≤ ∫ x in Icc (2:ℝ) 3, tilted c n q x := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub) measurableSet_Icc
      intro x hx
      exact mul_le_mul (window_lower n c hn hx) (Real.rpow_le_rpow (by norm_num) hx.1 hq)
        (Real.rpow_nonneg (by norm_num) _) ((Real.exp_pos _).le.trans (window_lower n c hn hx))
    _ ≤ _ := setIntegral_mono_set hi hnon (Eventually.of_forall hsub)

#print axioms tilted_integrable
#print axioms tilted_large_window

def capLoss (n c : ℕ) (q a : ℝ) : ℝ :=
  (∫ x in Ioc 0 1, tilted c n q x * (1-x^a)) /
    (∫ x in Ioi 0, tilted c n q x)

set_option maxHeartbeats 500000 in
theorem capLoss_nonnegative_upper (n c : ℕ) (hn : 6 ≤ n)
    (q a : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) :
    0 ≤ capLoss n c q a ∧ capLoss n c q a ≤ Real.exp 6 * (2:ℝ)^(-q) := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hs : IntegrableOn (fun x : ℝ => tilted c n q x * (1-x^a)) (Ioc 0 1) := by
    have hk : ContinuousOn (fun x : ℝ => 1-x^a) (Icc 0 1) :=
      continuousOn_const.sub ((Real.continuous_rpow_const ha).continuousOn)
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply IntervalIntegrable.mul_continuousOn
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (tilted_integrable n c q (by linarith)).mono_set Ioc_subset_Ioi_self
    · simpa [uIcc_of_le zero_le_one] using hk
  have hpoint : ∀ x ∈ Ioc (0:ℝ) 1,
      0 ≤ tilted c n q x * (1-x^a) ∧ tilted c n q x * (1-x^a) ≤ 1 := by
    intro x hx
    have hpow : ∀ r : ℝ, 0 ≤ r → x^r ≤ 1 := fun r hr =>
      Real.rpow_le_one hx.1.le hx.2 hr
    have hb : 0 ≤ 1-x/(n:ℝ) ∧ 1-x/(n:ℝ) ≤ 1 := by
      have hn0 : 0 < (n:ℝ) := by linarith
      refine ⟨sub_nonneg.mpr ((div_le_one hn0).2 (by linarith [hx.2])), ?_⟩
      linarith [div_nonneg hx.1.le hn0.le]
    unfold tilted scaledBeta
    rw [indicator_of_mem (show x ∈ Ioc 0 (n:ℝ) from ⟨hx.1, by linarith [hx.2]⟩)]
    have h1 := Real.rpow_nonneg hx.1.le a
    have h2 := Real.rpow_nonneg hx.1.le q
    have h3 := sub_nonneg.mpr (hpow a ha)
    have h4 := pow_nonneg hb.1 (n-c)
    constructor
    · positivity
    · calc
        _ ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (pow_le_one₀ hb.1 hb.2) (hpow q hq) h2 zero_le_one)
            (by linarith) h3 (by norm_num)
        _ = 1 := by norm_num
  have hnum0 : 0 ≤ ∫ x in Ioc (0:ℝ) 1, tilted c n q x * (1-x^a) :=
    setIntegral_nonneg measurableSet_Ioc (fun x hx => (hpoint x hx).1)
  have hnum1 : (∫ x in Ioc (0:ℝ) 1, tilted c n q x * (1-x^a)) ≤ 1 := by
    calc
      _ ≤ ∫ _x in Ioc (0:ℝ) 1, (1:ℝ) := by
        have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) :=
          integrableOn_const (by simp [Real.volume_Ioc])
        exact setIntegral_mono_on hs hc measurableSet_Ioc (fun x hx => (hpoint x hx).2)
      _ = _ := by simp
  have hlo := tilted_large_window c n hn q hq
  have hp : 0 < Real.exp (-6) * (2:ℝ)^q := by positivity
  unfold capLoss
  refine ⟨div_nonneg hnum0 (hp.le.trans hlo), ?_⟩
  calc
    _ ≤ 1 / (∫ x in Ioi 0, tilted c n q x) := div_le_div_of_nonneg_right hnum1 (hp.le.trans hlo)
    _ ≤ 1 / (Real.exp (-6) * (2:ℝ)^q) := div_le_div_of_nonneg_left zero_le_one hp hlo
    _ = _ := by rw [one_div, mul_inv, Real.exp_neg, inv_inv, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]

#print axioms capLoss_nonnegative_upper
end SphericalCap
