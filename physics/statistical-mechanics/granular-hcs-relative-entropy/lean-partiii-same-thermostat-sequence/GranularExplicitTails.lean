import GranularProximityBounds
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GranularLocal

lemma hot_shell_smooth {φ : ℝ→ℝ} (hφ : ShellBump φ) {R : ℝ} (hR : 1≤R) (lam : ℝ) :
    ContDiff ℝ (↑(⊤:ℕ∞)) (normalizedHotShell φ lam R) := by
  exact contDiff_const.smul (raw_shell_smooth φ hφ.smooth hφ.zero_le_left hR)

lemma hot_shell_support {φ : ℝ→ℝ} (hφ : ShellBump φ) {R : ℝ} (hR : 1≤R) (lam : ℝ)
    {v : Vel} (hv : v∉closedBall 0 (3*R)) : normalizedHotShell φ lam R v=0 := by
  unfold normalizedHotShell
  rw [Pi.smul_apply,rawRadialShell,hφ.outside _ (fun ht=>hv (mem_closedBall_zero_iff.mpr (by linarith [ht.2]))),smul_zero]

lemma hot_shell_jet_decay {φ : ℝ→ℝ} (hφ : ShellBump φ) (u : UnitSphere) (lam : ℝ) (n : ℕ) :
    ∃ C≥0,∀ R≥1,∀ x, ‖iteratedFDeriv ℝ n (normalizedHotShell φ lam R) x‖≤
      C*R^n*Real.exp (-lam*R) := by
  obtain ⟨c,hc,hcn⟩ := normalization_uniform_positive hφ u
  obtain ⟨B,hB,hBn⟩ := norm_raw_shell_jet_bound φ hφ.smooth hφ.zero_outside_closed hφ.zero_le_left n
  refine ⟨B/c,div_nonneg hB hc.le,?_⟩
  intro R hR x
  have hn := hc.trans_le (hcn R hR)
  have hS : ContDiffAt ℝ (↑n) (rawRadialShell φ R) x :=
    ((raw_shell_smooth φ hφ.smooth hφ.zero_le_left hR).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  unfold normalizedHotShell
  rw [iteratedFDeriv_const_smul_apply hS,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_left (Real.exp_nonneg _) hc (hcn R hR)) (hBn R hR x)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

lemma filler_as_dilation (lam : ℝ) {R : ℝ} (hR : 1≤R) (b : Vel→ℝ) :
    exactFiller lam R b=Real.exp (-2*lam*R) • (b ∘ scalarDilation R⁻¹) := by
  funext x
  exact exactFiller_apply lam R (zero_lt_one.trans_le hR) b x

lemma filler_smooth (lam : ℝ) {R : ℝ} (hR : 1≤R)
    {b : Vel→ℝ} (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b) :
    ContDiff ℝ (↑(⊤:ℕ∞)) (exactFiller lam R b) := by
  rw [filler_as_dilation lam hR]
  exact contDiff_const.smul (hb.comp (scalarDilation _).contDiff)

lemma filler_support (lam : ℝ) {R : ℝ} (hR : 1≤R)
    {b : Vel→ℝ} (hb : ∀ x : Vel,3≤‖x‖→b x=0) {v : Vel}
    (hv : v∉closedBall 0 (3*R)) : exactFiller lam R b v=0 := by
  have hR0 : 0<R := zero_lt_one.trans_le hR
  rw [exactFiller_apply lam R hR0, hb, mul_zero]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR0)]
  apply (le_inv_mul_iff₀ hR0).2
  rw [mem_closedBall_zero_iff] at hv
  linarith

lemma filler_jet_decay {lam : ℝ} (hlam : 0<lam)
    {b : Vel→ℝ} (hs : ContDiff ℝ (↑(⊤:ℕ∞)) b) (hz : ∀ x : Vel,3≤‖x‖→b x=0)
    (n : ℕ) : ∃ C≥0,∀ R≥1,∀ x, ‖iteratedFDeriv ℝ n (exactFiller lam R b) x‖≤
      C*Real.exp (-lam*R) := by
  obtain ⟨C,hC,hCn⟩ := compact_jet_bounds hs (isCompact_closedBall (0:Vel) 3) n
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro R hR x
  have hR0 := zero_le_one.trans hR
  rw [filler_as_dilation lam hR,iteratedFDeriv_const_smul_apply
    ((hs.comp (scalarDilation _).contDiff).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hx : ‖iteratedFDeriv ℝ n b (R⁻¹•x)‖≤C := by
    by_cases h : R⁻¹•x∈closedBall (0:Vel) 3
    · exact hCn n le_rfl _ h
    · rw [jet_zero_outside isClosed_closedBall (fun y hy=>hz y
          (le_of_not_ge (fun hle=>hy (mem_closedBall_zero_iff.mpr hle)))) h,norm_zero]
      exact zero_le_one.trans hC
  calc
    _ ≤ Real.exp (-2*lam*R)*C := mul_le_mul_of_nonneg_left ((norm_jet_dilate_le hs hR n x).trans hx) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [mul_comm C]
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hC)
      exact
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hlam.le hR0]))


noncomputable def actualPartIIITail (φ : ℝ→ℝ) (b : Vel→ℝ) (lam R : ℝ) : Vel→ℝ :=
  normalizedHotShell φ lam R + exactFiller lam R b

lemma physical_tail_jet_decay {φ : ℝ→ℝ} (hφ : ShellBump φ) (u : UnitSphere)
    {lam : ℝ} (hlam : 0<lam) {b : Vel→ℝ} (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b)
    (hbz : ∀ x : Vel,3≤‖x‖→b x=0) (n : ℕ) :
    ∃ C≥0, ∀ R≥1,∀ x,‖iteratedFDeriv ℝ n (actualPartIIITail φ b lam R) x‖≤
      C*R^n*Real.exp (-lam*R) := by
  obtain ⟨C,hC,hH⟩ := hot_shell_jet_decay hφ u lam n
  obtain ⟨B,hB,hF⟩ := filler_jet_decay hlam hb hbz n
  refine ⟨C+B,by positivity,?_⟩
  intro R hR x
  have hf := (hot_shell_smooth hφ hR lam).of_le (WithTop.coe_le_coe.mpr le_top : (↑(n:ℕ∞):WithTop ℕ∞)≤_)
  have hg := (filler_smooth lam hR hb).of_le (WithTop.coe_le_coe.mpr le_top : (↑(n:ℕ∞):WithTop ℕ∞)≤_)
  unfold actualPartIIITail
  rw [iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt]
  have hRp : 1≤R^n := one_le_pow₀ hR
  refine (norm_add_le _ _).trans ((add_le_add (hH R hR x) (hF R hR x)).trans ?_)
  have hx : B*Real.exp (-lam*R) ≤ B*R^n*Real.exp (-lam*R) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hRp) (Real.exp_nonneg _)
  linarith only [hx]
end GranularLocal
