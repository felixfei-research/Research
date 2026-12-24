import LiebActualLiftDiagonalAssembly

/-! The actual slack loss coefficient and continuity of weighted
multiplication at arbitrary limiting roots, including non-diagonal
limits. This supplies the core of continuity of E in Lemma 4, from
actual strongly convergent gradients and zero-node locality. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_variable_bounded_product_L2_limit
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (B : ℕ→X→ℝ) (b : X→ℝ) (hb : ∀ x,0≤b x ∧ b x≤1)
    (hbM : AEStronglyMeasurable b μ)
    (V : X→G) (Vn : ℕ→X→G)
    (hB : ∀ n x,0≤B n x ∧ B n x≤1)
    (hBM : ∀ n,AEStronglyMeasurable (B n) μ)
    (hV : AEStronglyMeasurable V μ) (hVn : ∀ n,AEStronglyMeasurable (Vn n) μ)
    (hVI : Integrable (fun x=>‖V x‖^2) μ)
    (hVnI : ∀ n,Integrable (fun x=>‖Vn n x‖^2) μ)
    (hDiffI : ∀ n,Integrable (fun x=>‖Vn n x-V x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖Vn n x-V x‖^2 ∂μ) atTop (𝓝 0))
    (hPoint : ∀ᵐ x ∂μ,V x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (b x))) :
    Tendsto (fun n=>∫ x,‖B n x • Vn n x-b x • V x‖^2 ∂μ) atTop (𝓝 0) := by
  let a (n : ℕ) (x : X) := |B n x-b x|
  have ha (n x) : 0≤a n x ∧ a n x≤1 := by
    refine ⟨abs_nonneg _,?_⟩
    dsimp [a]
    exact abs_le.mpr ⟨by linarith only [(hb x).2,(hB n x).1],by linarith only [(hb x).1,(hB n x).2]⟩
  have hAM (n) : AEStronglyMeasurable (a n) μ := by
    simpa only [a,Real.norm_eq_abs,Pi.sub_apply] using ((hBM n).sub hbM).norm
  have hLim : ∀ᵐ x ∂μ,V x=0 ∨ Tendsto (fun n=>a n x) atTop (𝓝 0) := by
    filter_upwards [hPoint] with x hx
    rcases hx with h|h
    · exact Or.inl h
    · right
      have he := (continuous_abs.tendsto (b x-b x)).comp (h.sub (tendsto_const_nhds (x:=b x)))
      simpa [a] using he
  have hCost := actual_weighted_gradient_vanishes_by_locality μ a V (fun _=>V) hAM hV
    (fun _=>hV) ha hLim hVI (fun _=>hVI) (fun _=>by simp) (by simp)
  let F (n : ℕ) (x : X) := (a n x*‖V x‖)^2
  let T (n : ℕ) (x : X) := ‖B n x • Vn n x-b x • V x‖^2
  have hFI (n) : Integrable (F n) μ := by
    apply hVI.mono' (by simpa only [F,Pi.mul_apply,Pi.pow_apply] using ((hAM n).mul hV.norm).pow 2)
    filter_upwards [] with x
    dsimp [F]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (mul_nonneg (ha n x).1 (norm_nonneg _)) (norm_nonneg _)).mpr
      (mul_le_of_le_one_left (norm_nonneg _) (ha n x).2)
  have hBound (n x) : T n x≤2*‖Vn n x-V x‖^2+2*F n x := by
    have he : B n x • Vn n x-b x • V x=B n x • (Vn n x-V x)+(B n x-b x) • V x := by
      rw [smul_sub,sub_smul]
      abel
    have h := norm_add_le (B n x • (Vn n x-V x)) ((B n x-b x) • V x)
    rw [←he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hB n x).1] at h
    have hn : ‖B n x • Vn n x-b x • V x‖≤‖Vn n x-V x‖+a n x*‖V x‖ :=
      h.trans (add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) (hB n x).2) _)
    have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤‖Vn n x-V x‖+a n x*‖V x‖)).mpr hn
    have hd := sq_nonneg (‖Vn n x-V x‖-a n x*‖V x‖)
    dsimp [T,F]
    nlinarith only [hh,hd]
  have hTI (n) : Integrable (T n) μ := by
    apply (((hDiffI n).const_mul 2).add ((hFI n).const_mul 2)).mono'
    · simpa only [T,Pi.smul_apply,Pi.sub_apply,Pi.pow_apply] using
        (((hBM n).smul (hVn n)).sub (hbM.smul hV)).norm.pow 2
    · filter_upwards [] with x
      dsimp [T]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hBound n x
  have hUp (n) : (∫ x,T n x ∂μ)≤2*(∫ x,‖Vn n x-V x‖^2 ∂μ)+2*(∫ x,F n x ∂μ) := by
    have h := integral_mono (hTI n) (((hDiffI n).const_mul 2).add ((hFI n).const_mul 2)) (hBound n)
    change (∫ x,T n x ∂μ)≤∫ x,2*‖Vn n x-V x‖^2+2*F n x ∂μ at h
    rw [integral_add ((hDiffI n).const_mul 2) ((hFI n).const_mul 2),integral_const_mul,integral_const_mul] at h
    exact h
  have hULim : Tendsto (fun n=>2*(∫ x,‖Vn n x-V x‖^2 ∂μ)+2*(∫ x,F n x ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((tendsto_const_nhds (x:=(2:ℝ))).mul hStrong).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hCost)
  exact squeeze_zero (fun n=>integral_nonneg fun x=>sq_nonneg _) hUp hULim


def slackLoss (r s : ℝ) : ℝ := if 0<r then max (r-s) 0/r else 0

theorem actual_slack_loss_bounds (r s : ℝ) (hr : 0≤r) (hs : 0≤s) :
    0≤slackLoss r s ∧ slackLoss r s≤1 := by
  unfold slackLoss
  split_ifs with h
  · exact ⟨div_nonneg (le_max_right _ _) h.le,(div_le_iff₀ h).mpr (by rw [one_mul]; exact max_le (by linarith) hr)⟩
  · norm_num

theorem actual_slack_loss_positive_limit
    (r s : ℕ→ℝ) (r0 s0 : ℝ) (hr0 : 0<r0)
    (hr : Tendsto r atTop (𝓝 r0)) (hs : Tendsto s atTop (𝓝 s0)) :
    Tendsto (fun n=>slackLoss (r n) (s n)) atTop (𝓝 (slackLoss r0 s0)) := by
  rw [slackLoss,if_pos hr0]
  have h := ((hr.sub hs).max (tendsto_const_nhds (x:=(0:ℝ)))).div hr hr0.ne'
  apply h.congr'
  filter_upwards [hr.eventually (lt_mem_nhds hr0)] with n hn
  simp [slackLoss,hn]

theorem actual_slack_loss_weighted_continuity
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (r s : ℕ→X→ℝ) (r0 s0 : X→ℝ)
    (R : ℕ→X→G) (R0 : X→G)
    (hr : ∀ n x,0≤r n x) (hs : ∀ n x,0≤s n x) (hr0 : ∀ x,0≤r0 x) (hs0 : ∀ x,0≤s0 x)
    (hRm : ∀ n,Measurable (r n)) (hSm : ∀ n,Measurable (s n))
    (hR0m : Measurable r0) (hS0m : Measurable s0)
    (hPoint : ∀ᵐ x ∂μ,Tendsto (fun n=>r n x) atTop (𝓝 (r0 x)) ∧
      Tendsto (fun n=>s n x) atTop (𝓝 (s0 x)))
    (hLocality : ∀ᵐ x ∂μ,r0 x=0→R0 x=0)
    (hR : ∀ n,AEStronglyMeasurable (R n) μ) (hR₀ : AEStronglyMeasurable R0 μ)
    (hRI : ∀ n,Integrable (fun x=>‖R n x‖^2) μ) (hR₀I : Integrable (fun x=>‖R0 x‖^2) μ)
    (hDiffI : ∀ n,Integrable (fun x=>‖R n x-R0 x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖R n x-R0 x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖slackLoss (r n x) (s n x) • R n x-
      slackLoss (r0 x) (s0 x) • R0 x‖^2 ∂μ) atTop (𝓝 0) := by
  let B (n : ℕ) (x : X) := slackLoss (r n x) (s n x)
  let b (x : X) := slackLoss (r0 x) (s0 x)
  have hMeas (rv sv : X→ℝ) (hrv : Measurable rv) (hsv : Measurable sv) :
      AEStronglyMeasurable (fun x=>slackLoss (rv x) (sv x)) μ := by
    apply Measurable.aestronglyMeasurable
    exact (((hrv.sub hsv).max measurable_const).div hrv).ite (measurableSet_lt measurable_const hrv) measurable_const
  have hLim : ∀ᵐ x ∂μ,R0 x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (b x)) := by
    filter_upwards [hPoint,hLocality] with x hx hz
    by_cases hp : r0 x=0
    · exact Or.inl (hz hp)
    · exact Or.inr (actual_slack_loss_positive_limit (fun n=>r n x) (fun n=>s n x) (r0 x) (s0 x)
        (lt_of_le_of_ne (hr0 x) (Ne.symm hp)) hx.1 hx.2)
  exact actual_variable_bounded_product_L2_limit μ B b
    (fun x=>actual_slack_loss_bounds _ _ (hr0 x) (hs0 x)) (hMeas r0 s0 hR0m hS0m) R0 R
    (fun n x=>actual_slack_loss_bounds _ _ (hr n x) (hs n x))
    (fun n=>hMeas (r n) (s n) (hRm n) (hSm n)) hR₀ hR hR₀I hRI hDiffI hStrong hLim

#print axioms actual_variable_bounded_product_L2_limit
#print axioms actual_slack_loss_bounds
#print axioms actual_slack_loss_positive_limit
#print axioms actual_slack_loss_weighted_continuity
end
end LiebFiniteSpinSewing
