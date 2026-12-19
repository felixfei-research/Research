import GranularShellSmooth
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GranularLocal

lemma jet_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E→ℝ} (hψ : ContDiff ℝ (↑(⊤:ℕ∞)) ψ) (i : ℕ) :
    Continuous (fun x=>‖iteratedFDeriv ℝ i ψ x‖) :=
  (hψ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm

lemma jet_zero_outside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E→ℝ} {K : Set E} (hK : IsClosed K) (hz : ∀ x∉K,ψ x=0)
    {x : E} (hx : x∉K) (i : ℕ) : iteratedFDeriv ℝ i ψ x=0 := by
  have he : ψ=ᶠ[𝓝 x] fun _=>0 := Filter.Eventually.mono (hK.isOpen_compl.mem_nhds hx) hz
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  simp

lemma compact_jet_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E→ℝ} (hψ : ContDiff ℝ (↑(⊤:ℕ∞)) ψ) {K : Set E} (hK : IsCompact K)
    (n : ℕ) : ∃ C≥1,∀ i≤n,∀ x∈K,‖iteratedFDeriv ℝ i ψ x‖≤C := by
  induction n with
  | zero =>
    obtain ⟨c,hc⟩ := (hK.image (jet_cont hψ 0)).bddAbove
    refine ⟨max 1 c,le_max_left _ _,fun i hi x hx=>?_⟩
    have he : i=0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact (hc (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨C,hC,hCn⟩ := ih
    obtain ⟨c,hc⟩ := (hK.image (jet_cont hψ (n+1))).bddAbove
    refine ⟨max C c,hC.trans (le_max_left _ _),fun i hi x hx=>?_⟩
    rcases Nat.le_succ_iff_eq_or_le.mp hi with rfl|hi
    · exact (hc (mem_image_of_mem _ hx)).trans (le_max_right _ _)
    · exact (hCn i hi x hx).trans (le_max_left _ _)

noncomputable def scalarDilation (R : ℝ) : Vel→L[ℝ] Vel :=
  R • ContinuousLinearMap.id ℝ Vel

lemma scalar_dilation_norm_le {R : ℝ} (hR : 1≤R) : ‖scalarDilation R⁻¹‖≤1 := by
  unfold scalarDilation
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hR))]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (zero_le_one.trans hR))
    ContinuousLinearMap.norm_id_le).trans (inv_le_one_of_one_le₀ hR)

lemma norm_jet_dilate_le {ψ : Vel→ℝ} (hψ : ContDiff ℝ (↑(⊤:ℕ∞)) ψ)
    {R : ℝ} (hR : 1≤R) (i : ℕ) (v : Vel) :
    ‖iteratedFDeriv ℝ i (ψ ∘ scalarDilation R⁻¹) v‖≤
      ‖iteratedFDeriv ℝ i ψ (R⁻¹•v)‖ := by
  rw [(scalarDilation R⁻¹).iteratedFDeriv_comp_right hψ v (WithTop.coe_le_coe.mpr le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  change _ * (∏ _ : Fin i, ‖scalarDilation R⁻¹‖) ≤ _
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (scalar_dilation_norm_le hR))

lemma norm_raw_shell_jet_bound (φ : ℝ→ℝ) (hφ : ContDiff ℝ (↑(⊤:ℕ∞)) φ)
    (hzero : ∀ t∉Icc (0:ℝ) 1,φ t=0) (hst : ∀ t≤0,φ t=0) (n : ℕ) :
    ∃ C≥0,∀ R≥1,∀ v : Vel, ‖iteratedFDeriv ℝ n (rawRadialShell φ R) v‖≤ C*R^n := by
  obtain ⟨A,hA,hAn⟩ := compact_jet_bounds hφ (isCompact_Icc (a := (0:ℝ)) (b := 1)) n
  obtain ⟨B,hB,hBn⟩ := compact_jet_bounds smoothRadius_contDiff (isCompact_closedBall (0:Vel) 2) n
  refine ⟨n.factorial*A*B^n,by positivity,?_⟩
  intro R hR v
  have hR0 : 0<R := zero_lt_one.trans_le hR
  let Ψ : Vel→ℝ := (fun t=>φ (t-R)) ∘ fun y=>R*smoothRadius y
  have hΨ : ContDiff ℝ (↑(⊤:ℕ∞)) Ψ :=
    (hφ.comp (contDiff_id.sub contDiff_const)).comp (contDiff_const.mul smoothRadius_contDiff)
  by_cases hv : v∈closedBall (0:Vel) (R+1)
  · have hid : rawRadialShell φ R=Ψ ∘ scalarDilation R⁻¹ := funext (raw_shell_scaled φ hst hR)
    rw [hid]
    refine (norm_jet_dilate_le hΨ hR n v).trans ?_
    let y : Vel := R⁻¹•v
    have hy : y∈closedBall (0:Vel) 2 := by
      rw [mem_closedBall_zero_iff] at hv ⊢
      dsimp [y]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR0)]
      calc
        _ ≤ R⁻¹*(R+1) := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hR0.le)
        _ ≤ 2 := by rw [mul_add,inv_mul_cancel₀ hR0.ne',mul_one]; linarith [inv_le_one_of_one_le₀ hR]
    have hb : ‖iteratedFDeriv ℝ n Ψ y‖≤n.factorial*A*(R*B)^n := by
      apply norm_iteratedFDeriv_comp_le
        (hφ.comp (contDiff_id.sub contDiff_const))
        (contDiff_const.mul smoothRadius_contDiff) (WithTop.coe_le_coe.mpr le_top) y
      · intro i hi
        change ‖iteratedFDeriv ℝ i (fun t=>φ (t-R)) (R*smoothRadius y)‖≤A
        rw [iteratedFDeriv_comp_sub]
        by_cases hi' : R*smoothRadius y-R∈Icc (0:ℝ) 1
        · exact hAn i hi _ hi'
        · rw [jet_zero_outside isClosed_Icc hzero hi']; simpa using (zero_le_one.trans hA)
      · intro i hi hi'
        change ‖iteratedFDeriv ℝ i (fun y=>R • smoothRadius y) y‖≤(R*B)^i
        rw [iteratedFDeriv_const_smul_apply' (smoothRadius_contDiff.contDiffAt),norm_smul,
          Real.norm_eq_abs,abs_of_pos hR0]
        exact (mul_le_mul_of_nonneg_left (hBn i hi' y hy) hR0.le).trans
          (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hR hB) (by omega))
    exact hb.trans_eq (by rw [mul_pow]; ring)
  · have hz (x : Vel) (hx : x∉closedBall (0:Vel) (R+1)) : rawRadialShell φ R x=0 := by
      rw [mem_closedBall_zero_iff] at hx
      exact hzero _ (fun ht=>hx (by linarith [ht.2]))
    rw [jet_zero_outside isClosed_closedBall hz hv,norm_zero]
    positivity
end GranularLocal
