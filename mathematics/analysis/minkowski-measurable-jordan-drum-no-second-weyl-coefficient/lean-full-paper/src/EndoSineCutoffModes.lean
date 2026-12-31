import EndoFiniteLpConvergence
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def endoCutSine (a : ℝ) (i n : ℕ) (x : ℝ) : ℝ := endoDirCut a n x*endoSin a i x
def endoCutMode (a b : ℝ) (k : ℕ×ℕ) (n : ℕ) (z : ℝ×ℝ) : ℝ :=
  endoCutSine a k.1 n z.1*endoCutSine b k.2 n z.2

theorem endo_sine_smooth (a : ℝ) (i : ℕ) : ContDiff ℝ ((⊤:ENat):WithTop ENat) (endoSin a i) := by
  unfold endoSin
  fun_prop
theorem endo_cutSine_smooth (a : ℝ) (i n : ℕ) :
    ContDiff ℝ ((⊤:ENat):WithTop ENat) (endoCutSine a i n) :=
  (endo_dirCut_smooth a n).mul (endo_sine_smooth a i)
theorem endo_cutMode_smooth (a b : ℝ) (k : ℕ×ℕ) (n : ℕ) :
    ContDiff ℝ ((⊤:ENat):WithTop ENat) (endoCutMode a b k n) :=
  ((endo_cutSine_smooth a k.1 n).comp contDiff_fst).mul ((endo_cutSine_smooth b k.2 n).comp contDiff_snd)

theorem endo_cutMode_tsupport (a b : ℝ) (k : ℕ×ℕ) (n : ℕ) :
    tsupport (endoCutMode a b k n) ⊆ Icc (endoCutSlope n)⁻¹ (a-(endoCutSlope n)⁻¹) ×ˢ
      Icc (endoCutSlope n)⁻¹ (b-(endoCutSlope n)⁻¹) := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro z hz
  have h : endoCutMode a b k n z≠0 := hz
  have hx : endoDirCut a n z.1≠0 := by
    intro H;apply h;simp [endoCutMode,endoCutSine,H]
  have hy : endoDirCut b n z.2≠0 := by
    intro H;apply h;simp [endoCutMode,endoCutSine,H]
  exact ⟨endo_dirCut_tsupport a n (subset_tsupport _ hx),endo_dirCut_tsupport b n (subset_tsupport _ hy)⟩

theorem endo_cutMode_support_open (a b : ℝ) (k : ℕ×ℕ) (n : ℕ) :
    tsupport (endoCutMode a b k n)⊆endoRectInterior a b := by
  intro z hz
  have H := endo_cutMode_tsupport a b k n hz
  have hn : 0<(endoCutSlope n)⁻¹ := inv_pos.mpr (endo_cut_slope_pos n)
  exact ⟨⟨hn.trans_le H.1.1,by linarith [H.1.2]⟩,⟨hn.trans_le H.2.1,by linarith [H.2.2]⟩⟩

theorem endo_cutSine_uniform {a : ℝ} (ha : 0<a) (i : ℕ) :
    ∃ C≥0,∀ n x,x∈Icc 0 a→‖endoCutSine a i n x‖≤C ∧ ‖deriv (endoCutSine a i n) x‖≤C :=
  endo_dirCut_product_uniform ha (endo_trig_C1 a true i) (endo_sin_edge_zero _ _) (endo_sin_edge_end ha _)

theorem endo_cutSine_eventual_eq (a : ℝ) (i : ℕ) {x : ℝ} (hx : x∈Ioo (0:ℝ) a) :
    ∀ᶠ n in atTop, endoCutSine a i n =ᶠ[𝓝 x] endoSin a i := by
  filter_upwards [endo_dirCut_eventually_one a hx] with n h
  filter_upwards [h] with y hy
  simp [endoCutSine,hy]

theorem endo_product_partial_x {f g : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : ℝ×ℝ) :
    fderiv ℝ (fun z : ℝ×ℝ=>f z.1*g z.2) z (1,0)=deriv f z.1*g z.2 := by
  have H : ContDiff ℝ 1 (fun z : ℝ×ℝ=>f z.1*g z.2) := (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)
  exact (endo_rect_actual_dx H z.1 z.2).unique (((hf.differentiable le_rfl z.1).hasDerivAt).mul_const (g z.2))
theorem endo_product_partial_y {f g : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : ℝ×ℝ) :
    fderiv ℝ (fun z : ℝ×ℝ=>f z.1*g z.2) z (0,1)=f z.1*deriv g z.2 := by
  have H : ContDiff ℝ 1 (fun z : ℝ×ℝ=>f z.1*g z.2) := (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)
  exact (endo_rect_actual_dy H z.1 z.2).unique (((hg.differentiable le_rfl z.2).hasDerivAt).const_mul (f z.1))

theorem endo_cutMode_partial_x (a b : ℝ) (k : ℕ×ℕ) (n : ℕ) (z : ℝ×ℝ) :
    fderiv ℝ (endoCutMode a b k n) z (1,0) =
      deriv (endoCutSine a k.1 n) z.1*endoCutSine b k.2 n z.2 :=
  endo_product_partial_x ((endo_cutSine_smooth a k.1 n).of_le (by simp))
    ((endo_cutSine_smooth b k.2 n).of_le (by simp)) z
theorem endo_cutMode_partial_y (a b : ℝ) (k : ℕ×ℕ) (n : ℕ) (z : ℝ×ℝ) :
    fderiv ℝ (endoCutMode a b k n) z (0,1) =
      endoCutSine a k.1 n z.1*deriv (endoCutSine b k.2 n) z.2 :=
  endo_product_partial_y ((endo_cutSine_smooth a k.1 n).of_le (by simp))
    ((endo_cutSine_smooth b k.2 n).of_le (by simp)) z

#print axioms endo_cutMode_smooth
#print axioms endo_cutMode_support_open
#print axioms endo_cutSine_uniform
#print axioms endo_cutSine_eventual_eq
#print axioms endo_cutMode_partial_x
#print axioms endo_cutMode_partial_y
end EndoConnected
