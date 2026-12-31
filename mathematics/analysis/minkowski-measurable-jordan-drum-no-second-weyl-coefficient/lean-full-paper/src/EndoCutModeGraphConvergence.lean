import EndoSineCutoffModes
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem endo_cutMode_eventual (a b : ℝ) (k : ℕ×ℕ) {z : ℝ×ℝ} (hz : z∈endoRectInterior a b) :
    ∀ᶠ n in atTop,
      endoCutMode a b k n z=endoRectMode a b true true k z ∧
      fderiv ℝ (endoCutMode a b k n) z (1,0)=fderiv ℝ (endoRectMode a b true true k) z (1,0) ∧
      fderiv ℝ (endoCutMode a b k n) z (0,1)=fderiv ℝ (endoRectMode a b true true k) z (0,1) := by
  filter_upwards [endo_cutSine_eventual_eq a k.1 hz.1,endo_cutSine_eventual_eq b k.2 hz.2] with n h1 h2
  have he1 := h1.eq_of_nhds
  have he2 := h2.eq_of_nhds
  refine ⟨?_,?_,?_⟩
  · simp [endoCutMode,endoRectMode,endoTrig,he1,he2]
  · rw [endo_cutMode_partial_x,h1.deriv_eq,he2]
    exact (endo_product_partial_x (endo_trig_C1 a true k.1) (endo_trig_C1 b true k.2) z).symm
  · rw [endo_cutMode_partial_y,h2.deriv_eq,he1]
    exact (endo_product_partial_y (endo_trig_C1 a true k.1) (endo_trig_C1 b true k.2) z).symm

theorem endo_cutMode_uniform {a b : ℝ} (ha : 0<a) (hb : 0<b) (k : ℕ×ℕ) :
    ∃ C≥0,∀ n z,z∈endoRectInterior a b→
      ‖endoCutMode a b k n z‖≤C ∧
      ‖fderiv ℝ (endoCutMode a b k n) z (1,0)‖≤C ∧
      ‖fderiv ℝ (endoCutMode a b k n) z (0,1)‖≤C := by
  obtain ⟨C,hC,h⟩:=endo_cutSine_uniform ha k.1
  obtain ⟨D,hD,h'⟩:=endo_cutSine_uniform hb k.2
  refine ⟨C*D,mul_nonneg hC hD,fun n z hz=>?_⟩
  have H := h n z.1 (Ioo_subset_Icc_self hz.1)
  have H' := h' n z.2 (Ioo_subset_Icc_self hz.2)
  rw [endo_cutMode_partial_x,endo_cutMode_partial_y]
  unfold endoCutMode
  simp only [norm_mul]
  exact ⟨mul_le_mul H.1 H'.1 (norm_nonneg _) hC,
    mul_le_mul H.2 H'.1 (norm_nonneg _) hC,
    mul_le_mul H.1 H'.2 (norm_nonneg _) hC⟩

theorem endo_cutMode_lp_convergence {a b : ℝ} (ha : 0<a) (hb : 0<b) (k : ℕ×ℕ) :
    let g:=endoRectMode a b true true k
    let hG:=endo_rectMode_C1 a b true true k
    let f:=endoCutMode a b k
    let hF (n : ℕ) : ContDiff ℝ 1 (f n) := (endo_cutMode_smooth a b k n).of_le (by simp)
    Tendsto (fun n=>(endo_rect_cont_memLp (a:=a) (b:=b) (hF n).continuous).toLp (f n)) atTop
      (𝓝 ((endo_rect_cont_memLp (a:=a) (b:=b) hG.continuous).toLp g)) ∧
    Tendsto (fun n=>(endo_rect_cont_memLp (a:=a) (b:=b) (endo_rect_actual_partial_cont (hF n) (1,0))).toLp
      (fun z=>fderiv ℝ (f n) z (1,0))) atTop
      (𝓝 ((endo_rect_cont_memLp (a:=a) (b:=b) (endo_rect_actual_partial_cont hG (1,0))).toLp (fun z=>fderiv ℝ g z (1,0)))) ∧
    Tendsto (fun n=>(endo_rect_cont_memLp (a:=a) (b:=b) (endo_rect_actual_partial_cont (hF n) (0,1))).toLp
      (fun z=>fderiv ℝ (f n) z (0,1))) atTop
      (𝓝 ((endo_rect_cont_memLp (a:=a) (b:=b) (endo_rect_actual_partial_cont hG (0,1))).toLp (fun z=>fderiv ℝ g z (0,1)))) := by
  dsimp only
  have hA : ∀ᵐ z ∂endoRectVolume a b,z∈endoRectInterior a b := by
    rw [endo_rect_measure_interior]
    exact ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  obtain ⟨C,hC,hU⟩:=endo_cutMode_uniform ha hb k
  have hG (z : ℝ×ℝ) (hz : z∈endoRectInterior a b) :
      ‖endoRectMode a b true true k z‖≤C ∧
      ‖fderiv ℝ (endoRectMode a b true true k) z (1,0)‖≤C ∧
      ‖fderiv ℝ (endoRectMode a b true true k) z (0,1)‖≤C := by
    obtain ⟨n,h⟩:=(endo_cutMode_eventual a b k hz).exists
    simpa only [h.1,h.2.1,h.2.2] using hU n z hz
  refine ⟨?_,?_,?_⟩
  · apply endo_finiteLp_convergence _ _ _ _ (2*C) (by positivity)
    · intro n
      filter_upwards [hA] with z hz
      exact (norm_sub_le _ _).trans (by linarith [(hU n z hz).1,(hG z hz).1])
    · filter_upwards [hA] with z hz
      exact (endo_cutMode_eventual a b k hz).mono fun _ h=>h.1
  · apply endo_finiteLp_convergence _ _ _ _ (2*C) (by positivity)
    · intro n
      filter_upwards [hA] with z hz
      exact (norm_sub_le _ _).trans (by linarith [(hU n z hz).2.1,(hG z hz).2.1])
    · filter_upwards [hA] with z hz
      exact (endo_cutMode_eventual a b k hz).mono fun _ h=>h.2.1
  · apply endo_finiteLp_convergence _ _ _ _ (2*C) (by positivity)
    · intro n
      filter_upwards [hA] with z hz
      exact (norm_sub_le _ _).trans (by linarith [(hU n z hz).2.2,(hG z hz).2.2])
    · filter_upwards [hA] with z hz
      exact (endo_cutMode_eventual a b k hz).mono fun _ h=>h.2.2

theorem endo_cutMode_physical_convergence {a b : ℝ} (ha : 0<a) (hb : 0<b) (k : ℕ×ℕ) :
    Tendsto (fun n=>endoRectPhysicalMap a b (endoSmoothRectJet a b (endoCutMode a b k n)
      ((endo_cutMode_smooth a b k n).of_le (by simp)))) atTop
      (𝓝 (endoRectPhysicalMap a b (endoModeJet a b true true k).val)) := by
  obtain ⟨hM,hX,hY⟩:=endo_cutMode_lp_convergence ha hb k
  have hG := (WithLp.prodContinuousLinearEquiv 2 ℝ (EndoRectL2 a b) (EndoRectL2 a b)).symm.continuous.continuousAt.tendsto.comp
    (hX.prodMk_nhds hY)
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ (EndoRectL2 a b) (EndoRectGrad a b)).symm.continuous.continuousAt.tendsto.comp
    (hM.prodMk_nhds hG)
  exact h

#print axioms endo_cutMode_lp_convergence
#print axioms endo_cutMode_physical_convergence
end EndoConnected
