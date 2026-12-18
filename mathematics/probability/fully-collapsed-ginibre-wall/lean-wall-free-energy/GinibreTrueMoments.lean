import GinibreScalarGram

open Matrix Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator

namespace GinibreWall

theorem diskMean_sub {F G : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G)) :
    diskMean (fun t θ => F t θ - G t θ) = diskMean F - diskMean G := by
  have hf (t : ℝ) : Continuous (F t) := hF.comp (continuous_const.prodMk continuous_id)
  have hg (t : ℝ) : Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
  have he (t : ℝ) :
      (∫ θ in (0:ℝ)..2*Real.pi, F t θ - G t θ) =
      (∫ θ in (0:ℝ)..2*Real.pi, F t θ) - ∫ θ in (0:ℝ)..2*Real.pi, G t θ :=
    intervalIntegral.integral_sub ((hf t).intervalIntegrable _ _) ((hg t).intervalIntegrable _ _)
  have h1 : Continuous (fun t => ∫ θ in (0:ℝ)..2*Real.pi, F t θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  have h2 : Continuous (fun t => ∫ θ in (0:ℝ)..2*Real.pi, G t θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG _ _
  unfold diskMean
  simp_rw [he,mul_sub]
  exact intervalIntegral.integral_sub (continuous_const.mul h1 |>.intervalIntegrable _ _)
    (continuous_const.mul h2 |>.intervalIntegrable _ _)

theorem diskMean_norm_le (F : ℝ → ℝ → ℂ) (C : ℝ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioc (0:ℝ) (2*Real.pi), ‖F t θ‖ ≤ C) :
    ‖diskMean F‖ ≤ C := by
  have hp : 0 < 2*Real.pi := by positivity
  unfold diskMean
  convert intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (1:ℝ)) (C := C) ?_ using 1
  · simp
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (2*Real.pi))
    (C := C) (fun θ hθ => h t ht θ (by simpa [uIoc_of_le hp.le] using hθ))
  rw [sub_zero, abs_of_pos hp] at hu
  exact (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)

theorem continuous_trueDiskGram (a L : ℝ) :
    Continuous (Function.uncurry (trueDiskGram a L)) := by
  unfold Function.uncurry trueDiskGram
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry diskSymbol
  fun_prop

theorem continuous_tayDiskGram (m : ℕ) (a L : ℝ) :
    Continuous (Function.uncurry (tayDiskGram m a L)) := by
  unfold Function.uncurry tayDiskGram
  apply continuous_finset_sum
  intro k _
  apply continuous_finset_sum
  intro l _
  unfold diskWord
  fun_prop

theorem disk_gram_mean_approx (m p : ℕ) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    let R := max 1 (Real.exp (L*Real.sqrt 2)^2 * L)
    ‖diskMean (fun t θ => trueDiskGram a L t θ ^ p) -
        diskMean (fun t θ => tayDiskGram m a L t θ ^ p)‖ ≤
      ((p:ℝ)*R^p)*((2*Real.exp (L*Real.sqrt 2))*scalarTaylorTail (L*Real.sqrt 2) m*L) := by
  dsimp only
  have h1 : Continuous (Function.uncurry (fun t θ => trueDiskGram a L t θ ^ p)) :=
    (continuous_trueDiskGram a L).pow p
  have h2 : Continuous (Function.uncurry (fun t θ => tayDiskGram m a L t θ ^ p)) :=
    (continuous_tayDiskGram m a L).pow p
  rw [← diskMean_sub h1 h2]
  apply diskMean_norm_le
  intro t ht θ hθ
  exact interval_disk_power_approx m p a L t θ ha hL ht.1.le ht.2

/-- The true Hermite Gram integral truncated at L, without Taylor truncation:
all actual normalized power traces converge to the disk symbol integral. -/
theorem trueGram_power_trace_disk (p : ℕ) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ => (trueGramInt n a L ^ p).trace/(n:ℂ)) atTop
      (𝓝 (diskMean (fun t θ => trueDiskGram a L t θ ^ p))) := by
  let R := max 1 (Real.exp (L*Real.sqrt 2)^2 * L)
  let E := fun m => ((p:ℝ)*R^p)*((2*Real.exp (L*Real.sqrt 2))*scalarTaylorTail (L*Real.sqrt 2) m*L)
  have he : Tendsto E atTop (𝓝 0) := by
    have h0 := scalarTaylorTail_tendsto (L*Real.sqrt 2) (by positivity)
    unfold E
    simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.mul h0).mul tendsto_const_nhds) :
      Tendsto E atTop (𝓝 (((p:ℝ)*R^p)*((2*Real.exp (L*Real.sqrt 2))*0*L))))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hE : ∀ᶠ m : ℕ in atTop, E m < ε/3 :=
    he.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))
  obtain ⟨m,hm⟩ := hE.exists
  have hh := (Metric.tendsto_nhds.mp (tayGram_power_trace_disk m p a L ha hL)) (ε/3) (by positivity)
  filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hM := interval_gram_trace_approx n m p (by omega) a L ha hL
  have hD := disk_gram_mean_approx m p a L ha hL
  dsimp only at hM hD
  change _ ≤ E m at hM
  change _ ≤ E m at hD
  rw [dist_eq_norm] at hn ⊢
  let A := (trueGramInt n a L ^ p).trace/(n:ℂ)
  let B := (tayGram n m a L ^ p).trace/(n:ℂ)
  let C := diskMean (fun t θ => tayDiskGram m a L t θ ^ p)
  let D := diskMean (fun t θ => trueDiskGram a L t θ ^ p)
  change ‖A-D‖ < ε
  have hBD : ‖B-C‖ < ε/3 := hn
  have hDM : ‖C-D‖ ≤ E m := by rw [norm_sub_rev]; exact hD
  calc
    _ ≤ ‖A-B‖+‖B-C‖+‖C-D‖ := by
      rw [show A-D = ((A-B)+(B-C))+(C-D) by ring]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ < _ := by linarith

#print axioms disk_gram_mean_approx
#print axioms trueGram_power_trace_disk
end GinibreWall
