import CapBetaMoment
import CapProductLimit
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace SphericalCap

def gammaCap (j : ℕ) (a : ℝ) : ℝ :=
  ∫ x in Ioi (0:ℝ), exp (-x) * cappedWeight j a x

theorem gammaCap_pos (j : ℕ) (a : ℝ) (ha : 0 ≤ a) : 0 < gammaCap j a := by
  let g (x : ℝ) := exp (-x) * cappedWeight j a x
  have hp : ∀ x ∈ Ioi (0:ℝ), 0 < g x := by
    intro x hx
    have hx' : 0 < x := hx
    unfold g cappedWeight
    exact mul_pos (exp_pos _) (mul_pos (pow_pos hx' _) (rpow_pos_of_pos (by positivity) _))
  have hi : IntegrableOn g (Ioi 0) := by
    apply (gamma_envelope (j:ℝ) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])).mono'
    · unfold g cappedWeight
      fun_prop
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have hx' : 0 < x := hx
      rw [Real.norm_eq_abs, abs_of_pos (hp x hx), rpow_natCast]
      unfold g cappedWeight
      have he : exp (-x) ≤ exp (-x/2) := exp_le_exp.mpr (by linarith)
      have hM := rpow_le_one_of_one_le_of_nonpos (le_max_left 1 x) (neg_nonpos.mpr ha)
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (pow_nonneg hx'.le _) hM) (exp_pos _).le).trans
          (mul_le_mul_of_nonneg_right he (pow_nonneg hx'.le _))
  unfold gammaCap
  change 0 < ∫ x in Ioi (0:ℝ), g x
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => (hp x hx).le)) hi]
  have hs : Function.support g ∩ Ioi (0:ℝ) = Ioi 0 :=
    inter_eq_right.mpr (fun x hx => (hp x hx).ne')
  rw [hs, Real.volume_Ioi]
  simp

def finiteCapRatio (m n k : ℕ) (a : ℝ) : ℝ :=
  capScaled n (m+k) a / ∫ x in Ioi (0:ℝ), tilted (m+k+1) n (((m+k:ℕ):ℝ)-a) x

def limitingCapRatio (m k : ℕ) (a : ℝ) : ℝ :=
  gammaCap (m+k) a / Gamma (((m+k:ℕ):ℝ)-a+1)

theorem finiteCapRatio_bounds (m n k : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hn : m+k < n) (ha' : a < (m:ℝ)+1) :
    0 ≤ finiteCapRatio m n k a ∧ finiteCapRatio m n k a ≤ 1 := by
  let j := m+k
  have hq : -1 < (j:ℝ)-a := by
    dsimp [j]; push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ)≤k)]
  have hz : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 < ((n-(j+1):ℕ):ℝ)+1 := by positivity
  have hden : 0 < ∫ x in Ioi (0:ℝ), tilted (j+1) n ((j:ℝ)-a) x := by
    rw [tilted_scaled_beta _ _ _ (by omega), realBeta_eq_gamma _ _ (by linarith) hv]
    exact mul_pos (rpow_pos_of_pos hz _)
      (div_pos (mul_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos hv))
        (Gamma_pos_of_pos (by linarith)))
  have hnum : 0 ≤ capScaled n j a := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hh := tilted_nonnegative n (j+1) 0 hx
    simp only [tilted, rpow_zero, mul_one] at hh
    have hx' : 0 < x := hx
    exact mul_nonneg hh (mul_nonneg (pow_nonneg hx'.le _) (rpow_nonneg (by positivity) _))
  refine ⟨div_nonneg hnum hden.le, (div_le_one hden).2 ?_⟩
  unfold capScaled
  rw [actual_capped_integral_eq _ _ _ _ ha hq]
  apply sub_le_self
  apply setIntegral_nonneg measurableSet_Ioc
  intro x hx
  exact mul_nonneg (tilted_nonnegative _ _ _ hx.1)
    (sub_nonneg.mpr (rpow_le_one hx.1.le hx.2 ha))

theorem finiteCapRatio_product_limit (m : ℕ) (a : ℝ)
    (hma : (m:ℝ) ≤ a) (ha' : a < (m:ℝ)+1) :
    0 < (∏' k, limitingCapRatio m k a) ∧
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range (n-m), finiteCapRatio m n k a) atTop
      (𝓝 (∏' k, limitingCapRatio m k a)) := by
  have ha : 0 ≤ a := (Nat.cast_nonneg m).trans hma
  let r (n k : ℕ) := if 6 ≤ n+m ∧ k < n then finiteCapRatio m (n+m) k a else 1
  let R := fun k => limitingCapRatio m k a
  let B := fun k : ℕ => (exp 6 * (2:ℝ)^(a-m)) * (1/2:ℝ)^k
  have hR0 (k : ℕ) : 0 < R k := by
    apply div_pos (gammaCap_pos _ _ ha)
    apply Gamma_pos_of_pos
    push_cast
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hc (k : ℕ) : Tendsto (fun n => r n k) atTop (𝓝 (R k)) := by
    have hj : -1 < ((m+k:ℕ):ℝ)-a := by
      push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ)≤k)]
    have h := (actual_capped_ratio_limit (m+k) a ha hj).comp (tendsto_add_atTop_nat m)
    apply h.congr'
    filter_upwards [eventually_ge_atTop (6:ℕ), eventually_gt_atTop k] with n h6 hk
    simp [r, finiteCapRatio, capScaled, show 6 ≤ n+m by omega, hk, Function.comp_def]
  have hbounds (n k : ℕ) : 0 ≤ r n k ∧ r n k ≤ 1 := by
    unfold r
    split
    · rename_i h
      exact finiteCapRatio_bounds m (n+m) k a ha (by omega) ha'
    · norm_num
  have hB0 (k : ℕ) : 0 ≤ B k := by dsimp [B]; positivity
  have hBsum : Summable B := by
    apply Summable.mul_left
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb (n k : ℕ) : 1-r n k ≤ B k := by
    unfold r
    split
    · rename_i h
      by_cases hk0 : k = 0
      · subst k
        have hB1 : 1 ≤ B 0 := by
          dsimp [B]
          rw [pow_zero, mul_one]
          exact one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num))
            (one_le_rpow (by norm_num) (sub_nonneg.mpr hma))
        linarith [(hbounds n 0).1, show r n 0 = finiteCapRatio m (n+m) 0 a by simp [r, h]]
      · have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hq : 0 ≤ ((m+k:ℕ):ℝ)-a := by push_cast; linarith
        have hh : 1-finiteCapRatio m (n+m) k a = capLoss (n+m) (m+k+1) (((m+k:ℕ):ℝ)-a) a := by
          unfold finiteCapRatio capScaled capLoss
          rw [actual_capped_integral_eq _ _ _ _ ha (by linarith)]
          have hden : 0 < ∫ x in Ioi (0:ℝ), tilted (m+k+1) (n+m) (((m+k:ℕ):ℝ)-a) x :=
            (mul_pos (exp_pos _) (rpow_pos_of_pos (by norm_num) _)).trans_le
              (tilted_large_window _ _ h.1 _ hq)
          field_simp [hden.ne']
          ring
        rw [hh]
        refine (capLoss_nonnegative_upper _ _ h.1 _ _ hq ha).2.trans_eq ?_
        push_cast
        convert geometric_deficit_majorant (a-m) k using 2 <;> ring
    · simpa using hB0 k
  have hR1 (k : ℕ) : R k ≤ 1 := le_of_tendsto (hc k)
    (Eventually.of_forall fun n => (hbounds n k).2)
  have hbR (k : ℕ) : 1-R k ≤ B k := le_of_tendsto
    (tendsto_const_nhds.sub (hc k)) (Eventually.of_forall fun n => hb n k)
  obtain ⟨hpos,hlim⟩ := actual_positive_tprod_limit r R B
    (fun n k => (hbounds n k).1) (fun n k => (hbounds n k).2) hR0 hR1 hc hB0 hBsum hb hbR
  have hsub : Tendsto (fun n : ℕ => n-m) atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop (k+m)).mono fun n hn => by omega
  refine ⟨hpos, (hlim.comp hsub).congr' ?_⟩
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (6:ℕ)] with n hnm hn6
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simp [r, Function.comp_def, Nat.sub_add_cancel hnm, hn6, hk']

#print axioms gammaCap_pos
#print axioms finiteCapRatio_bounds
#print axioms finiteCapRatio_product_limit
end SphericalCap
