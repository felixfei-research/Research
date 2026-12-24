import LiebActualNormalizedSliceConvergence

/-! The all-coordinate bounded product components in Lemma 4 really
converge to the specified diagonal values, rather than merely having
the correct density. We use the strong L² multiplier theorem and
the exact positive-density scalar limits. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_theta_h_diagonal_limits
    (E r s : ℕ→ℝ) (v : ℝ) (hv : 0<v) (hE : ∀ n,0<E n)
    (hElim : Tendsto E atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 v)) (hs : Tendsto s atTop (𝓝 v)) :
    let δ (n : ℕ) := min (1/2:ℝ) (Real.sqrt (E n))
    Tendsto (fun n=>slackTheta (δ n) (r n) (s n)) atTop (𝓝 1) ∧
      Tendsto (fun n=>slackH (δ n) (r n) (s n)) atTop (𝓝 0) := by
  let δ (n : ℕ) := min (1/2:ℝ) (Real.sqrt (E n))
  have hδ : Tendsto δ atTop (𝓝 0) := (actual_slack_scale_rates E hE hElim).2.1
  have hC : Tendsto (fun n=>slackC (δ n)) atTop (𝓝 1) := by
    unfold slackC
    have h := (Real.continuous_sqrt.tendsto (1-(0:ℝ)^2)).comp
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (hδ.pow 2))
    simpa using h
  have hM : Tendsto (fun n=>min (r n) (s n)) atTop (𝓝 v) := by simpa using hr.min hs
  have hRaw := (hC.mul hM).div hr hv.ne'
  have hRaw' : Tendsto (fun n=>slackC (δ n)*min (r n) (s n)/r n) atTop (𝓝 1) := by
    simpa only [one_mul,div_self hv.ne'] using hRaw
  have hTheta : Tendsto (fun n=>slackTheta (δ n) (r n) (s n)) atTop (𝓝 1) := by
    apply hRaw'.congr'
    filter_upwards [hr.eventually (lt_mem_nhds hv)] with n hn
    simp [slackTheta,hn]
  have hH : Tendsto (fun n=>slackH (δ n) (r n) (s n)) atTop (𝓝 0) := by
    unfold slackH
    have h := (Real.continuous_sqrt.tendsto ((1:ℝ)-1^2)).comp
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (hTheta.pow 2))
    simpa using h
  exact ⟨hTheta,hH⟩

def wholeSlackFactor {d N : ℕ} (δ : ℝ) (r s : Position d→ℝ)
    (α : Fin N→Fin 2) (X : Config d N) : ℝ :=
  ∏ j,slackFactor δ r s (α j) (X j)

theorem actual_whole_slack_factor_bounds
    {d N : ℕ} (δ : ℝ) (r s : Position d→ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x) (α : Fin N→Fin 2) (X : Config d N) :
    0≤wholeSlackFactor δ r s α X ∧ wholeSlackFactor δ r s α X≤1 := by
  unfold wholeSlackFactor
  exact ⟨Finset.prod_nonneg (fun j _=>(actual_slack_factor_nonnegative_le_one δ r s hδ hδ₁ hr hs (α j) (X j)).1),
    Finset.prod_le_one (fun j _=>(actual_slack_factor_nonnegative_le_one δ r s hδ hδ₁ hr hs (α j) (X j)).1)
      (fun j _=>(actual_slack_factor_nonnegative_le_one δ r s hδ hδ₁ hr hs (α j) (X j)).2)⟩

theorem actual_whole_slack_factor_diagonal
    {d N : ℕ} (E : ℕ→ℝ) (r s : ℕ→Position d→ℝ) (v : Position d→ℝ)
    (hE : ∀ n,0<E n) (hElim : Tendsto E atTop (𝓝 0))
    (α : Fin N→Fin 2) (X : Config d N) (hv : ∀ j,0<v (X j))
    (hr : ∀ j,Tendsto (fun n=>r n (X j)) atTop (𝓝 (v (X j))))
    (hs : ∀ j,Tendsto (fun n=>s n (X j)) atTop (𝓝 (v (X j)))) :
    Tendsto (fun n=>wholeSlackFactor (min (1/2:ℝ) (Real.sqrt (E n))) (r n) (s n) α X)
      atTop (𝓝 (if α=(fun _=>0) then 1 else 0)) := by
  classical
  let δ (n : ℕ) := min (1/2:ℝ) (Real.sqrt (E n))
  let L (j : Fin N) : ℝ := if α j=0 then 1 else 0
  have hL (j) : Tendsto (fun n=>slackFactor (δ n) (r n) (s n) (α j) (X j)) atTop (𝓝 (L j)) := by
    have h := actual_theta_h_diagonal_limits E (fun n=>r n (X j)) (fun n=>s n (X j)) (v (X j))
      (hv j) hE hElim (hr j) (hs j)
    by_cases hj : α j=0
    · simpa [L,slackFactor,hj,δ] using h.1
    · simpa [L,slackFactor,hj,δ] using h.2
  have htt := tendsto_finset_prod Finset.univ (fun j _=>hL j)
  have he : (∏ j,L j)=(if α=(fun _=>0) then 1 else 0) := by
    by_cases hα : α=(fun _=>0)
    · simp [L,hα]
    · have hj : ∃ j,α j≠0 := by
        by_contra! h
        exact hα (funext h)
      obtain ⟨j,hj⟩ := hj
      rw [if_neg hα]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L,hj])
  rw [←he]
  exact htt

theorem actual_bounded_product_L2_diagonal
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (B : ℕ→X→ℝ) (b : ℝ) (hb : b=0 ∨ b=1)
    (V : X→G) (Vn : ℕ→X→G)
    (hB : ∀ n x,0≤B n x ∧ B n x≤1)
    (hBM : ∀ n,AEStronglyMeasurable (B n) μ)
    (hV : AEStronglyMeasurable V μ) (hVn : ∀ n,AEStronglyMeasurable (Vn n) μ)
    (hVI : Integrable (fun x=>‖V x‖^2) μ)
    (hVnI : ∀ n,Integrable (fun x=>‖Vn n x‖^2) μ)
    (hDiffI : ∀ n,Integrable (fun x=>‖Vn n x-V x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖Vn n x-V x‖^2 ∂μ) atTop (𝓝 0))
    (hPoint : ∀ᵐ x ∂μ,V x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 b)) :
    Tendsto (fun n=>∫ x,‖B n x • Vn n x-b • V x‖^2 ∂μ) atTop (𝓝 0) := by
  let a (n : ℕ) (x : X) := |B n x-b|
  have ha (n x) : 0≤a n x ∧ a n x≤1 := by
    refine ⟨abs_nonneg _,?_⟩
    rcases hb with rfl|rfl
    · simpa [a,abs_of_nonneg (hB n x).1] using (hB n x).2
    · dsimp [a]
      rw [abs_of_nonpos (sub_nonpos.mpr (hB n x).2)]
      linarith only [(hB n x).1]
  have hAM (n) : AEStronglyMeasurable (a n) μ := by
    simpa only [a,Real.norm_eq_abs,Pi.sub_apply] using ((hBM n).sub aestronglyMeasurable_const).norm
  have hLim : ∀ᵐ x ∂μ,V x=0 ∨ Tendsto (fun n=>a n x) atTop (𝓝 0) := by
    filter_upwards [hPoint] with x hx
    rcases hx with h|h
    · exact Or.inl h
    · right
      have he := (continuous_abs.tendsto (b-b)).comp (h.sub (tendsto_const_nhds (x:=b)))
      simpa [a] using he
  have hCost := actual_weighted_gradient_vanishes_by_locality μ a V (fun _=>V) hAM hV
    (fun _=>hV) ha hLim hVI (fun _=>hVI) (fun _=>by simp) (by simp)
  let F (n : ℕ) (x : X) := (a n x*‖V x‖)^2
  let T (n : ℕ) (x : X) := ‖B n x • Vn n x-b • V x‖^2
  have hFI (n) : Integrable (F n) μ := by
    apply hVI.mono' (by simpa only [F,Pi.mul_apply,Pi.pow_apply] using ((hAM n).mul hV.norm).pow 2)
    filter_upwards [] with x
    dsimp [F]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (mul_nonneg (ha n x).1 (norm_nonneg _)) (norm_nonneg _)).mpr
      (mul_le_of_le_one_left (norm_nonneg _) (ha n x).2)
  have hBound (n x) : T n x≤2*‖Vn n x-V x‖^2+2*F n x := by
    have he : B n x • Vn n x-b • V x=B n x • (Vn n x-V x)+(B n x-b) • V x := by
      rw [smul_sub,sub_smul]
      abel
    have h := norm_add_le (B n x • (Vn n x-V x)) ((B n x-b) • V x)
    rw [←he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hB n x).1] at h
    have hn : ‖B n x • Vn n x-b • V x‖≤‖Vn n x-V x‖+a n x*‖V x‖ :=
      h.trans (add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) (hB n x).2) _)
    have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤‖Vn n x-V x‖+a n x*‖V x‖)).mpr hn
    have hd := sq_nonneg (‖Vn n x-V x‖-a n x*‖V x‖)
    dsimp [T,F]
    nlinarith only [hh,hd]
  have hTI (n) : Integrable (T n) μ := by
    apply (((hDiffI n).const_mul 2).add ((hFI n).const_mul 2)).mono'
    · simpa only [T,Pi.smul_apply,Pi.sub_apply,Pi.pow_apply] using
        (((hBM n).smul (hVn n)).sub (aestronglyMeasurable_const.smul hV)).norm.pow 2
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

#print axioms actual_theta_h_diagonal_limits
#print axioms actual_whole_slack_factor_bounds
#print axioms actual_whole_slack_factor_diagonal
#print axioms actual_bounded_product_L2_diagonal
end
end LiebFiniteSpinSewing
