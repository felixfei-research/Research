import CapFiniteSplit
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace SphericalCap

def lowNormalized (n j : ℕ) (a : ℝ) : ℝ := capScaled n j a / baseScaled n j

def gammaCappedMean (j : ℕ) (a : ℝ) : ℝ := gammaCap j a / Gamma ((j:ℝ)+1)

theorem lowNormalized_limit (j : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => lowNormalized n j a) atTop (𝓝 (gammaCappedMean j a)) :=
  (capped_gamma_limit (j+1) j a ha).div (tilted_gamma_limit (j+1) j
    (by linarith [(Nat.cast_nonneg j : (0:ℝ)≤j)]))
    (Gamma_pos_of_pos (by positivity)).ne'

def capConstantSix (m : ℕ) (b : ℝ) : ℝ :=
  (sqrt 2 * sqrt π)⁻¹ ^ m *
    exp (-b*m-∑ i ∈ Finset.range m, (i:ℝ)) *
    absoluteOneChargeConstant b *
    (∏ k ∈ Finset.range m, Gamma ((k:ℝ)+1)) *
    (∏ k ∈ Finset.range m, gammaCappedMean k ((m:ℝ)+b)) *
    ∏' k, limitingCapRatio m k ((m:ℝ)+b)

theorem cappedCharge_eq_six (m : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    0 < capConstantSix m b ∧
      Tendsto (fun n : ℕ => cappedCharge ((m:ℝ)+b) n / (n:ℝ)^(((m:ℝ)+b)^2/2)) atTop
        (𝓝 (capConstantSix m b)) := by
  let a := (m:ℝ)+b
  let p := b^2/2
  let AP := ∏ k ∈ Finset.range m, gammaCappedMean k a
  let GP := ∏ k ∈ Finset.range m, (k.factorial:ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨hpos,hT⟩ := finiteCapRatio_product_limit m a (by dsimp [a]; linarith)
    (by dsimp [a]; linarith)
  have hlow : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range m, lowNormalized n j a) atTop (𝓝 AP) :=
    tendsto_finset_prod _ fun j _ => lowNormalized_limit j a ha
  have hsub : Tendsto (fun n : ℕ => n-m) atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop (k+m)).mono fun n hn => by omega
  have hU := (uncappedCharge_absolute_limit b hb hb1).comp hsub
  have hs := (smallFactor_tendsto m).rpow_const (Or.inl one_ne_zero : (1:ℝ) ≠ 0 ∨ 0 ≤ p)
  simp only [one_rpow] at hs
  have hst := (normalizedStirlingBlock_limit m b).mul_const GP
  have h := (((hlow.mul hU).mul hs).mul hst).mul hT
  have hgoal : (AP * absoluteOneChargeConstant b * 1 *
      (exp (-b*m) * (sqrt 2 * sqrt π)⁻¹ ^ m *
        exp (-∑ i ∈ Finset.range m, (i:ℝ)) * GP)) *
      (∏' k, limitingCapRatio m k a) = capConstantSix m b := by
    unfold capConstantSix GP a
    simp only [Gamma_nat_eq_factorial, exp_sub]
    rw [div_eq_mul_inv, ← exp_neg]
    ring
  rw [hgoal] at h
  refine ⟨?_, h.congr' ?_⟩
  · rw [← hgoal]
    have hAP : 0 < AP := Finset.prod_pos fun k _ =>
      div_pos (gammaCap_pos k a ha) (Gamma_pos_of_pos (by positivity))
    have hGP : 0 < GP := Finset.prod_pos fun _ _ => by positivity
    have hUpos : 0 < absoluteOneChargeConstant b := exp_pos _
    positivity
  · filter_upwards [eventually_gt_atTop m] with n hn
    have hm : m ≤ n := hn.le
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnm : 0 < ((n-m:ℕ):ℝ) := by exact_mod_cast (show 0 < n-m by omega)
    have hscale : smallFactor n m ^ p = ((n-m:ℕ):ℝ)^p / (n:ℝ)^p := by
      have he : smallFactor n m = ((n-m:ℕ):ℝ)/(n:ℝ) := by
        unfold smallFactor
        rw [Nat.cast_sub hm]
        field_simp
      rw [he, Real.div_rpow hnm.le hn'.le]
    have he : (∏ j ∈ Finset.range m, capBetaMoment n j a) =
        (n:ℝ)^(a*m) * ∏ j ∈ Finset.range m, lowNormalized n j a := by
      calc
        _ = ∏ j ∈ Finset.range m, (n:ℝ)^a * lowNormalized n j a := by
          apply Finset.prod_congr rfl
          intro j hj
          exact capBetaMoment_scaled n j a ((Finset.mem_range.mp hj).trans hn)
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          ← rpow_natCast, ← rpow_mul hn'.le]
    dsimp only [Function.comp_apply]
    rw [← integerFactor_eq m n b (by omega) hm, hscale, cappedCharge_finite_split m n b hb1 hm, he]
    have hp : (n:ℝ)^(a^2/2) * (n:ℝ)^((m:ℝ)^2/2) =
        (n:ℝ)^p * (n:ℝ)^(a*m) := by
      rw [← rpow_add hn', ← rpow_add hn']
      congr 1
      unfold a p
      ring
    dsimp [a,p] at hp ⊢
    field_simp [(rpow_pos_of_pos hn' (b^2/2)).ne', (rpow_pos_of_pos hnm (b^2/2)).ne',
      (rpow_pos_of_pos hn' (((m:ℝ)+b)^2/2)).ne']
    linear_combination (norm := ring) (∏ j ∈ Finset.range m, lowNormalized n j ((m:ℝ)+b)) *
      uncappedCharge b (n-m) * finiteIntegerFactor m n b *
      (∏ k ∈ Finset.range (n-m), finiteCapRatio m n k ((m:ℝ)+b)) * hp

theorem range_index_sum_real (m : ℕ) :
    (∑ i ∈ Finset.range m, (i:ℝ)) = (m:ℝ)*((m:ℝ)-1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem capConstantSix_printed (m : ℕ) (b : ℝ) :
    capConstantSix m b = (2*π)^(-(m:ℝ)/2) *
      exp (-b*m-(m:ℝ)*((m:ℝ)-1)/2) * absoluteOneChargeConstant b *
      (∏ k ∈ Finset.range m, Gamma ((k:ℝ)+1)) *
      (∏ k ∈ Finset.range m, gammaCappedMean k ((m:ℝ)+b)) *
      (∏' k, limitingCapRatio m k ((m:ℝ)+b)) := by
  unfold capConstantSix
  rw [range_index_sum_real, ← sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    sqrt_eq_rpow, ← rpow_neg (by positivity : (0:ℝ) ≤ 2*π),
    ← rpow_natCast, ← rpow_mul (by positivity : (0:ℝ) ≤ 2*π)]
  congr 6
  ring

theorem cappedCharge_eq_six_floor (a : ℝ) (ha : 0 ≤ a) :
    0 < capConstantSix ⌊a⌋₊ (a-⌊a⌋₊) ∧
    Tendsto (fun n : ℕ => cappedCharge a n / (n:ℝ)^(a^2/2)) atTop
      (𝓝 (capConstantSix ⌊a⌋₊ (a-⌊a⌋₊))) := by
  have hb : 0 ≤ a-(⌊a⌋₊:ℝ) := sub_nonneg.mpr (Nat.floor_le ha)
  have hb1 : a-(⌊a⌋₊:ℝ) < 1 := by linarith [Nat.lt_floor_add_one a]
  have h := cappedCharge_eq_six ⌊a⌋₊ (a-⌊a⌋₊) hb hb1
  have he : (⌊a⌋₊:ℝ)+(a-(⌊a⌋₊:ℝ)) = a := by ring
  exact ⟨h.1, by simpa only [he] using h.2⟩

#print axioms cappedCharge_eq_six
#print axioms capConstantSix_printed
#print axioms cappedCharge_eq_six_floor
end SphericalCap
