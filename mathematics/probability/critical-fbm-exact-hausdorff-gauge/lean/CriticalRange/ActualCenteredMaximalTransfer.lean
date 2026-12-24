import CriticalRange.ActualUniformBallSmoothing
import CriticalRange.CriticalUniformMaximalLayercake

/-! The only external input in the centered maximal argument is the
classical weak (1,1) bound for the literal Euclidean centered maximal
operator. Bounded-part truncation, the uniform strong step, and the
L^m(occupation) to L^(m+1)(Lebesgue) transfer are actual proofs. -/

open Set Filter MeasureTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

/-- Named classical Hardy--Littlewood centered weak (1,1) theorem in
the exact normalized Euclidean rational-ball implementation. Restricting
the classical operator to rational radii can only shrink its
superlevel set. -/
def ClassicalCenteredHardyLittlewoodWeakOneOne (d : ℕ) (W : ℝ≥0∞) : Prop :=
  ∀ (f : CriticalSpatial d → ℝ≥0∞), Measurable f →
    (∫⁻ z, f z ∂volume)≠∞ → ∀ a : ℝ≥0∞, 0<a → a≠∞ →
      volume {y | a<actualRationalCenteredMaximal d f y} ≤
        W*(∫⁻ z, f z ∂volume)/a

theorem actual_centered_maximal_add_const_majorant (d : ℕ)
    (f g : CriticalSpatial d → ℝ≥0∞) (hg : Measurable g) (a : ℝ≥0∞)
    (h : ∀ z, f z≤g z+a) (y : CriticalSpatial d) :
    actualRationalCenteredMaximal d f y ≤ actualRationalCenteredMaximal d g y+a := by
  unfold actualRationalCenteredMaximal
  refine iSup_le (fun q => iSup_le (fun hq => ?_))
  let v := criticalBallVolume d (q:ℝ)
  have hv₀ : v≠0 := (critical_ball_volume_pos d hq).ne'
  have hvTop : v≠∞ := critical_ball_volume_ne_top d (q:ℝ)
  have hgB : (∫⁻ z in Metric.ball y (q:ℝ), g z ∂volume) ≤
      v*actualRationalCenteredMaximal d g y :=
    (ENNReal.div_le_iff' hv₀ hvTop).1 (le_iSup_of_le q (le_iSup_of_le hq le_rfl))
  apply (ENNReal.div_le_iff' hv₀ hvTop).2
  calc
    _ ≤ ∫⁻ z in Metric.ball y (q:ℝ), g z+a ∂volume := lintegral_mono h
    _ = (∫⁻ z in Metric.ball y (q:ℝ), g z ∂volume)+a*v := by
      rw [lintegral_add_left hg,setLIntegral_const,critical_ball_volume_at_center]
    _ ≤ v*actualRationalCenteredMaximal d g y+a*v := add_le_add_right hgB _
    _ = _ := by simp only [actualRationalCenteredMaximal,mul_add,mul_comm a v]

theorem actual_centered_maximal_bounded (d : ℕ) (f : CriticalSpatial d → ℝ≥0∞)
    (B : ℝ≥0∞) (hB : ∀ y, f y≤B) (y : CriticalSpatial d) :
    actualRationalCenteredMaximal d f y≤B := by
  have hz : actualRationalCenteredMaximal d (fun _ => 0) y=0 := by
    simp [actualRationalCenteredMaximal]
  have h0 (z : CriticalSpatial d) : f z≤0+B := by rw [zero_add]; exact hB z
  simpa only [hz,zero_add] using
    actual_centered_maximal_add_const_majorant d f (fun _=>0) measurable_const B h0 y

theorem actual_centered_maximal_truncated_tail (d : ℕ) (W : ℝ≥0∞)
    (hWeak : ClassicalCenteredHardyLittlewoodWeakOneOne d W)
    (f : CriticalSpatial d → ℝ≥0∞) (hf : Measurable f)
    (hf₁ : (∫⁻ z, f z ∂volume)≠∞) (B : ℝ≥0∞) (hBTop : B≠∞)
    (hB : ∀ z, f z≤B) (t : ℝ) (ht : 0<t) :
    volume {y | t<(actualRationalCenteredMaximal d f y).toReal} ≤
      W*(∫⁻ z, criticalHighCut f t z ∂volume)/ENNReal.ofReal (t/2) := by
  let a := ENNReal.ofReal (t/2)
  let g := criticalHighCut f t
  have ha : 0<a := ENNReal.ofReal_pos.2 (by positivity)
  have haTop : a≠∞ := ENNReal.ofReal_ne_top
  have hMTop (y : CriticalSpatial d) : actualRationalCenteredMaximal d f y≠∞ :=
    ne_top_of_le_ne_top hBTop (actual_centered_maximal_bounded d f B hB y)
  have hfTop (y : CriticalSpatial d) : f y≠∞ := ne_top_of_le_ne_top hBTop (hB y)
  have hg : Measurable g := (critical_high_cut_measurable f hf).comp measurable_prodMk_left
  have hgf (z : CriticalSpatial d) : g z≤f z := by
    unfold g criticalHighCut
    split_ifs <;> simp
  have hg₁ : (∫⁻ z, g z ∂volume)≠∞ := ne_top_of_le_ne_top hf₁ (lintegral_mono hgf)
  have hbound (z : CriticalSpatial d) : f z≤g z+a := by
    by_cases hz : t<2*(f z).toReal
    · simpa only [g,criticalHighCut,hz,if_true] using
        (le_add_of_nonneg_right (zero_le a) : f z≤f z+a)
    · simp only [g,criticalHighCut,hz,if_false,zero_add]
      rw [← ENNReal.ofReal_toReal (hfTop z)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [le_of_not_gt hz])
  have htwo : a+a=ENNReal.ofReal t := by
    dsimp only [a]
    rw [← ENNReal.ofReal_add (by positivity : 0≤t/2) (by positivity : 0≤t/2)]
    congr 1
    ring
  have hsub : {y : CriticalSpatial d | t<(actualRationalCenteredMaximal d f y).toReal} ⊆
      {y | a<actualRationalCenteredMaximal d g y} := by
    intro y hy
    change a < actualRationalCenteredMaximal d g y
    have hY : ENNReal.ofReal t<actualRationalCenteredMaximal d f y :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht.le (hMTop y)).2 hy
    refine lt_of_not_ge (fun hY' => hY.not_ge ?_)
    exact (actual_centered_maximal_add_const_majorant d f g hg a hbound y).trans
      ((add_le_add_right hY' a).trans_eq htwo)
  exact (measure_mono hsub).trans (hWeak g hg hg₁ a ha haTop)

theorem actual_centered_maximal_weighted_uniform (d : ℕ) (W : ℝ≥0∞) (hW : 1≤W)
    (hWeak : ClassicalCenteredHardyLittlewoodWeakOneOne d W)
    (f : CriticalSpatial d → ℝ≥0∞) (hf : Measurable f)
    (hf₁ : (∫⁻ z, f z ∂volume)≠∞) (B : ℝ≥0∞) (hBTop : B≠∞)
    (hB : ∀ z, f z≤B) (m : ℕ) (hm : 0<m) :
    (∫⁻ z, (actualRationalCenteredMaximal d f z)^m*f z ∂volume) ≤
      ((16:ℝ≥0∞)*W)^m * ∫⁻ z, (f z)^(m+1) ∂volume := by
  let M := actualRationalCenteredMaximal d f
  have hM : Measurable M := actual_centered_maximal_measurable d f hf
  have hMf (z : CriticalSpatial d) : M z≠∞ :=
    ne_top_of_le_ne_top hBTop (actual_centered_maximal_bounded d f B hB z)
  have hTail := actual_centered_maximal_truncated_tail d W hWeak f hf hf₁ B hBTop hB
  have hStrong := critical_strong_power_from_truncated_weak_tail volume f M hf hM
    (fun z => ne_top_of_le_ne_top hBTop (hB z)) hMf W hTail m hm
  have hPoint (z : CriticalSpatial d) : (M z)^m*f z≤(M z)^(m+1)+(f z)^(m+1) := by
    rcases le_total (f z) (M z) with h|h
    · exact ((mul_le_mul_left' h ((M z)^m)).trans_eq (pow_succ _ _).symm).trans
        (le_add_of_nonneg_right (zero_le _))
    · exact ((mul_le_mul_right' (pow_le_pow_left' h m) (f z)).trans_eq
        (pow_succ _ _).symm).trans (le_add_of_nonneg_left (zero_le _))
  have h2 : (2:ℝ≥0∞)^(m+2) ≤ (8:ℝ≥0∞)^m := by
    calc
      _ ≤ (2:ℝ≥0∞)^(3*m) := pow_le_pow_right' (by norm_num) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  have hWm : W≤W^m := by simpa only [pow_one] using pow_le_pow_right' hW (show 1≤m from hm)
  have h8 : (1:ℝ≥0∞)≤(8*W)^m :=
    one_le_pow₀ (n:=m) ((by norm_num : (1:ℝ≥0∞)≤8).trans
      ((mul_one _).symm.le.trans (mul_le_mul_left' hW _)))
  have hC : (2:ℝ≥0∞)^(m+2)*W+1≤(16*W)^m := by
    calc
      _ ≤ (8:ℝ≥0∞)^m*W^m+(8*W)^m :=
        add_le_add (mul_le_mul' h2 hWm) h8
      _ = 2*(8*W)^m := by rw [← mul_pow,two_mul]
      _ ≤ (2:ℝ≥0∞)^m*(8*W)^m := by
        have htwo : (2:ℝ≥0∞) ≤ (2:ℝ≥0∞)^m := by
          have hpow : (2:ℝ≥0∞)^(1:ℕ) ≤ (2:ℝ≥0∞)^m :=
            pow_le_pow_right' (by norm_num) (show 1≤m from hm)
          simpa only [pow_one] using hpow
        exact mul_le_mul_right' htwo _
      _ = _ := by rw [← mul_pow,← mul_assoc]; norm_num
  calc
    _ ≤ ∫⁻ z, (M z)^(m+1)+(f z)^(m+1) ∂volume := lintegral_mono hPoint
    _ = (∫⁻ z, (M z)^(m+1) ∂volume)+(∫⁻ z, (f z)^(m+1) ∂volume) :=
      lintegral_add_left (hM.pow_const _) _
    _ ≤ ((2:ℝ≥0∞)^(m+2)*W)*(∫⁻ z, (f z)^(m+1) ∂volume) +
        (∫⁻ z, (f z)^(m+1) ∂volume) := add_le_add_right hStrong _
    _ = ((2:ℝ≥0∞)^(m+2)*W+1)*(∫⁻ z, (f z)^(m+1) ∂volume) := by rw [add_mul,one_mul]
    _ ≤ _ := mul_le_mul_right' hC _

theorem actual_cutoff_power_le_smoothed_power (d : ℕ)
    (μ : Measure (CriticalSpatial d)) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0<ε)
    (W : ℝ≥0∞) (hW : 1≤W) (hWeak : ClassicalCenteredHardyLittlewoodWeakOneOne d W)
    (m : ℕ) (hm : 0<m) :
    (∫⁻ y, (actualMeasureRationalCutoff d μ ε y)^m ∂μ) ≤
      (actualBallMaximalTransferConstant d*((16:ℝ≥0∞)*W))^m *
        ∫⁻ z, (actualBallSmoothedDensity d μ ε z)^(m+1) ∂volume := by
  let f := actualBallSmoothedDensity d μ ε
  let B := μ univ / criticalBallVolume d ε
  have hBTop : B≠∞ := ENNReal.div_ne_top (measure_ne_top μ univ)
    (critical_ball_volume_pos d hε).ne'
  have hf₁ : (∫⁻ z, f z ∂volume)≠∞ := by
    rw [show (∫⁻ z, f z ∂volume)=μ univ from actual_ball_smoothed_total_mass d μ hε]
    exact measure_ne_top μ univ
  have hw := actual_centered_maximal_weighted_uniform d W hW hWeak f
    (actual_ball_smoothed_measurable d μ ε) hf₁ B hBTop
    (actual_ball_smoothed_uniform_bound d μ) m hm
  apply (actual_rational_cutoff_weighted_moment_le d μ hε m).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_left' hw _

end
end CriticalRange
