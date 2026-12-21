import SteklovActualThinMaxArea
import SteklovActualThinLocalEventual

/-!
The actual geometry of a saturating spectral sequence. Positivity and the
literal index cap are required only eventually, so the zero Steklov
eigenvalue at index zero causes no impossible assumption. The physical
slice and volume definitions are those already used for actual convex
bodies.
-/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
namespace SharpSteklov
namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)

private theorem actual_body_area_toReal_le_maximum_width :
    ((volume : Measure Plane) K.carrier).toReal ≤ K.actualMaximumWidth := by
  have hM : 0 ≤ K.actualMaximumWidth := by
    obtain ⟨q,hq,hEq,hqN,hMax⟩ := K.actualMaximumWidth_attained
    rw [hEq]
    exact hqN
  have hVol : (volume : Measure Plane) K.carrier ≤ ENNReal.ofReal K.actualMaximumWidth := by
    rw [K.actual_body_volume_eq_width_lintegral]
    calc
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal K.actualMaximumWidth := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
        exact ENNReal.ofReal_le_ofReal (K.width_le_actualMaximumWidth hx)
      _ = _ := by rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
  simpa only [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hVol

private theorem actual_body_area_toReal_ge_trim_lower
    {e b : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/2) (hb : 0 ≤ b)
    (hWidth : ∀ x ∈ Icc e (1-e), b ≤ K.width x) :
    b*(1-2*e) ≤ ((volume : Measure Plane) K.carrier).toReal := by
  have hI : Icc e (1-e) ⊆ Icc (0 : ℝ) 1 := fun _ hx =>
    ⟨he.trans hx.1,hx.2.trans (by linarith)⟩
  have hI0 : 0 ≤ 1-2*e := by linarith
  have hVol : ENNReal.ofReal (b*(1-2*e)) ≤ (volume : Measure Plane) K.carrier := by
    calc
      _ = ∫⁻ _ in Icc e (1-e), ENNReal.ofReal b := by
        rw [setLIntegral_const,Real.volume_Icc,← ENNReal.ofReal_mul hb]
        congr 1
        ring
      _ ≤ ∫⁻ x in Icc e (1-e), ENNReal.ofReal (K.width x) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
        exact ENNReal.ofReal_le_ofReal (hWidth x hx)
      _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (K.width x) :=
        lintegral_mono_set hI
      _ = _ := K.actual_body_volume_eq_width_lintegral.symm
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hb hI0)] using
    ENNReal.toReal_mono K.compact.measure_lt_top.ne hVol

private theorem actual_scaled_max_area_eventually_of_local
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hLocal : ∀ e : ℝ, 0 < e → e < 1/2 → ∀ d : ℝ, 0 < d →
      ∀ᶠ n in atTop, ∀ x ∈ Icc e (1-e), |(t n/2)*(K n).width x-1| < d)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ n in atTop,
      (1-ζ < (t n/2)*(K n).actualMaximumWidth ∧ (t n/2)*(K n).actualMaximumWidth < 1+ζ) ∧
      (1-ζ < (t n/2)*((volume : Measure Plane) (K n).carrier).toReal ∧
        (t n/2)*((volume : Measure Plane) (K n).carrier).toReal < 1+ζ) := by
  let d := min (1/4 : ℝ) (ζ/8)
  have hd : 0 < d := lt_min (by norm_num) (div_pos hζ (by norm_num))
  have hd4 : d ≤ 1/4 := min_le_left _ _
  have hdζ : d ≤ ζ/8 := min_le_right _ _
  have hdHalf : d < 1/2 := hd4.trans_lt (by norm_num)
  have hdOne : 0 < 1-d := by linarith
  filter_upwards [hLocal d hd hdHalf d hd,ht] with n h htn
  let Q := t n/2
  have hQ : 0 < Q := div_pos htn (by norm_num)
  let M := (K n).actualMaximumWidth
  have hLower (x : ℝ) (hx : x ∈ Icc d (1-d)) : 1-d < Q*(K n).width x := by
    have ha := (abs_lt.mp (h x hx)).1
    dsimp only [Q]
    linarith only [ha]
  have hUpper (x : ℝ) (hx : x ∈ Icc d (1-d)) : Q*(K n).width x < 1+d := by
    have ha := (abs_lt.mp (h x hx)).2
    dsimp only [Q]
    linarith only [ha]
  have hMaxL : 1-ζ < Q*M := by
    have hMid : (1/2 : ℝ) ∈ Icc d (1-d) := ⟨by linarith,by linarith⟩
    have hw := hLower _ hMid
    have hwM := (K n).width_le_actualMaximumWidth (by norm_num : (1/2 : ℝ) ∈ Icc 0 1)
    exact (by linarith : 1-ζ < 1-d).trans
      (hw.trans_le (mul_le_mul_of_nonneg_left hwM hQ.le))
  have hMaxU : Q*M < 1+ζ := by
    obtain ⟨x,hx,hNear⟩ := (K n).actualMaximumWidth_near_trim hd hdHalf
    have hUM : (1-d)*(Q*M) < 1+d := by
      have h' := (mul_le_mul_of_nonneg_left hNear hQ.le).trans_lt (hUpper x hx)
      calc
        _ = Q*((1-d)*M) := by ring
        _ < _ := h'
    have hGap : 1+d < (1-d)*(1+ζ) := by
      have hmul := mul_le_mul_of_nonneg_right (show (3/4 : ℝ) ≤ 1-d by linarith) hζ.le
      nlinarith only [hmul,hdζ,hζ]
    exact (mul_lt_mul_iff_right₀ hdOne).mp (hUM.trans hGap)
  refine ⟨⟨hMaxL,hMaxU⟩,?_,?_⟩
  · let b := (1-d)/Q
    have hb : 0 ≤ b := div_nonneg hdOne.le hQ.le
    have hc (x : ℝ) (hx : x ∈ Icc d (1-d)) : b ≤ (K n).width x := by
      dsimp only [b]
      apply (div_le_iff₀ hQ).2
      rw [mul_comm ((K n).width x)]
      exact (hLower x hx).le
    have hA := (K n).actual_body_area_toReal_ge_trim_lower hd.le hdHalf.le hb hc
    have mh := mul_le_mul_of_nonneg_left hA hQ.le
    have hb' : Q*b = 1-d := mul_div_cancel₀ _ hQ.ne'
    have hAx : (1-d)*(1-2*d) ≤ Q*((volume : Measure Plane) (K n).carrier).toReal := by
      calc
        _ = Q*(b*(1-2*d)) := by rw [← mul_assoc,hb']
        _ ≤ _ := mh
    exact (by nlinarith [sq_nonneg d] : 1-ζ < (1-d)*(1-2*d)).trans_le hAx
  · exact (mul_le_mul_of_nonneg_left (K n).actual_body_area_toReal_le_maximum_width hQ.le).trans_lt hMaxU

theorem actual_thin_convex_max_width_and_area_rigidity_of_eventual_index_cap
    (Ks : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (hCap : ∀ᶠ n in atTop, (Ks n).ActualTrialIndexCap (t n) n)
    (hWidth : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ x ∈ Icc (0 : ℝ) 1, (Ks n).width x ≤ d)
    (hRate : Tendsto (fun n : ℕ => t n/(n : ℝ)) atTop (𝓝 (Real.pi/stripAlpha))) :
    Tendsto (fun n : ℕ => (t n/2)*(Ks n).actualMaximumWidth) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (t n/2)*((volume : Measure Plane) (Ks n).carrier).toReal) atTop (𝓝 1) := by
  have hE {ζ : ℝ} (hζ : 0 < ζ) :=
    actual_scaled_max_area_eventually_of_local Ks t ht
      (fun e he he' d hd => actual_thin_convex_local_width_rigidity_of_eventual_index_cap Ks t
        ht hCap hWidth hRate he he' hd) hζ
  constructor
  · apply tendsto_order.2
    constructor
    · intro r hr
      filter_upwards [hE (sub_pos.mpr hr)] with n hn
      simpa only [sub_sub_cancel] using hn.1.1
    · intro r hr
      filter_upwards [hE (sub_pos.mpr hr)] with n hn
      linarith only [hn.1.2]
  · apply tendsto_order.2
    constructor
    · intro r hr
      filter_upwards [hE (sub_pos.mpr hr)] with n hn
      simpa only [sub_sub_cancel] using hn.2.1
    · intro r hr
      filter_upwards [hE (sub_pos.mpr hr)] with n hn
      linarith only [hn.2.2]


private theorem physical_rigidity_time_rebase (t n a : ℝ) (ht : 0 < t) :
    (2/(t/n))*((t/2)*a) = n*a := by
  by_cases hn : n=0
  · simp [hn]
  · field_simp [hn,ht.ne'] <;> ring

theorem actual_thin_convex_literally_scaled_geometry_of_eventual_index_cap
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (hCap : ∀ᶠ n in atTop, (K n).ActualTrialIndexCap (t n) n)
    (hWidth : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ x ∈ Icc (0 : ℝ) 1, (K n).width x ≤ d)
    (hRate : Tendsto (fun n : ℕ => t n/(n : ℝ)) atTop (𝓝 (Real.pi/stripAlpha))) :
    (∀ e : ℝ, 0 < e → e < 1/2 → ∀ d : ℝ, 0 < d →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc e (1-e), |(n : ℝ)*(K n).width x-2*stripAlpha/Real.pi| < d) ∧
    Tendsto (fun n : ℕ => (n : ℝ)*(K n).actualMaximumWidth) atTop (𝓝 (2*stripAlpha/Real.pi)) ∧
    Tendsto (fun n : ℕ => (n : ℝ)*((volume : Measure Plane) (K n).carrier).toReal)
      atTop (𝓝 (2*stripAlpha/Real.pi)) := by
  let F (n : ℕ) := 2/(t n/(n : ℝ))
  let a := 2*stripAlpha/Real.pi
  have ha : 0 < a := div_pos (mul_pos (by norm_num) stripAlpha_positive) Real.pi_pos
  have hFc : (2 : ℝ)/(Real.pi/stripAlpha)=a := by
    dsimp only [a]
    rw [div_div_eq_mul_div]
  have hF : Tendsto F atTop (𝓝 a) := by
    have hConst : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have h := hConst.div hRate (div_pos Real.pi_pos stripAlpha_positive).ne'
    rw [hFc] at h
    exact h
  obtain ⟨hMax,hArea⟩ := actual_thin_convex_max_width_and_area_rigidity_of_eventual_index_cap K t ht
    hCap hWidth hRate
  have hEq : ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, F n*((t n/2)*v) = (n : ℝ)*v :=
    ht.mono fun n htn v => physical_rigidity_time_rebase _ _ _ htn
  refine ⟨?_,?_,?_⟩
  · intro e he he' d hd
    let b := min 1 (d/2)
    have hb : 0 < b := lt_min zero_lt_one (div_pos hd (by norm_num))
    have hb1 : b ≤ 1 := min_le_left _ _
    have hbd : b ≤ d/2 := min_le_right _ _
    let δ := d/(2*(a+1))
    have hδ : 0 < δ := div_pos hd (mul_pos (by norm_num) (by linarith))
    have hF' : ∀ᶠ n in atTop, |F n-a| < b := by
      filter_upwards [hF.eventually (Metric.ball_mem_nhds a hb)] with n hn
      simpa only [Metric.mem_ball,Real.dist_eq] using hn
    filter_upwards [hF',actual_thin_convex_local_width_rigidity_of_eventual_index_cap K t ht
      hCap hWidth hRate he he' hδ,hEq] with n hn hLoc hEqn
    intro x hx
    let r := (t n/2)*(K n).width x
    have hr : |r-1| < δ := hLoc x hx
    have hA : |F n| ≤ a+1 := by
      have h := abs_add_le (F n-a) a
      have heq : F n-a+a = F n := sub_add_cancel _ _
      rw [heq,abs_of_pos ha] at h
      exact h.trans ((add_le_add_right (hn.le.trans hb1) a).trans_eq (add_comm 1 a))
    change |(n : ℝ)*(K n).width x-a| < d
    rw [← hEqn ((K n).width x)]
    change |F n*r-a| < d
    have heq : F n*r-a = F n*(r-1)+(F n-a) := by ring
    rw [heq]
    have hEst := abs_add_le (F n*(r-1)) (F n-a)
    rw [abs_mul] at hEst
    have hProd : |F n| * |r-1| ≤ d/2 := by
      have H := mul_le_mul hA hr.le (abs_nonneg _) (by linarith : 0 ≤ a+1)
      exact H.trans_eq (by dsimp only [δ]; field_simp [ha.ne',show a+1 ≠ 0 by linarith] <;> ring)
    exact hEst.trans_lt (by linarith [hn.trans_le hbd])
  · have h := (hF.mul hMax).congr' (hEq.mono fun n hn => hn ((K n).actualMaximumWidth))
    simpa only [mul_one,a] using h
  · have h := (hF.mul hArea).congr' (hEq.mono fun n hn =>
      hn (((volume : Measure Plane) (K n).carrier).toReal))
    simpa only [mul_one,a] using h

#print axioms actual_thin_convex_max_width_and_area_rigidity_of_eventual_index_cap
#print axioms actual_thin_convex_literally_scaled_geometry_of_eventual_index_cap

end DiameterAlignedBody
end SharpSteklov
