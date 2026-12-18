import AABModel
open Set Finset
open scoped ContDiff NNReal
noncomputable section
namespace OnlineTreeControl

def block (K : ℕ) (M : ℝ) : Set (State K × Rates K) :=
  {z | feasible z} ×ˢ Icc 0 (fun _ => M)

theorem block_compact (K : ℕ) (M : ℝ) : IsCompact (block K M) :=
  (feasible_compact K).prod isCompact_Icc

theorem block_convex (K : ℕ) (M : ℝ) : Convex ℝ (block K M) :=
  (feasible_convex K).prod (convex_Icc _ _)

theorem smooth_lipschitz_on_compact_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}
    (hs : IsCompact s) (hc : Convex ℝ s) {f : E → F}
    (hf : ContDiff ℝ ∞ f) :
    ∃ L : ℝ≥0, LipschitzOnWith L f s := by
  have h : Continuous (fun x => ‖fderiv ℝ f x‖₊) :=
    (hf.continuous_fderiv (by simp)).nnnorm
  obtain ⟨L,hL⟩ := hs.bddAbove_image h.continuousOn
  exact ⟨L,hc.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => (hf.differentiable (by simp)) x)
    (fun x hx => hL ⟨x,hx,rfl⟩)⟩

theorem uniform_control_model (K : ℕ) (M : ℝ) :
    ∃ Ld Lc : ℝ≥0, ∃ Bd Bc : ℝ≥0,
      LipschitzOnWith Ld (fun p : State K × Rates K => dynamics p.1 p.2) (block K M) ∧
      LipschitzOnWith Lc (fun p : State K × Rates K => running p.1 p.2) (block K M) ∧
      (∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ Bd) ∧
      (∀ p ∈ block K M, |running p.1 p.2| ≤ Bc) := by
  have hc := block_compact K M
  have hcv := block_convex K M
  obtain ⟨Ld,hLd⟩ := smooth_lipschitz_on_compact_convex hc hcv (joint_dynamics_smooth K)
  obtain ⟨Lc,hLc⟩ := smooth_lipschitz_on_compact_convex hc hcv (joint_running_smooth K)
  obtain ⟨Bd,hBd⟩ := hc.bddAbove_image ((joint_dynamics_smooth K).continuous.nnnorm.continuousOn)
    (f := fun p : State K × Rates K => ‖dynamics p.1 p.2‖₊)
  obtain ⟨Bc,hBc⟩ := hc.bddAbove_image ((joint_running_smooth K).continuous.nnnorm.continuousOn)
    (f := fun p : State K × Rates K => ‖running p.1 p.2‖₊)
  refine ⟨Ld,Lc,Bd,Bc,hLd,hLc,?_,?_⟩
  · intro p hp
    exact_mod_cast hBd ⟨p,hp,rfl⟩
  · intro p hp
    rw [← Real.norm_eq_abs]
    exact_mod_cast hBc ⟨p,hp,rfl⟩

#print axioms uniform_control_model
end OnlineTreeControl
