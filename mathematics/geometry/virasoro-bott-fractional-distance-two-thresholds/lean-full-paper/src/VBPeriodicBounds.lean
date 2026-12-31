import VBBlendEstimate
import CircleLog
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

theorem vb_periodic_toIco (f : ℝ→ℝ) (hp : Periodic f turn) (x : ℝ) :
    f x=f (toIcoMod (show 0<turn by unfold turn; positivity) 0 x) := by
  have hturn : 0<turn := by unfold turn; positivity
  let y := toIcoMod hturn 0 x
  have H := hp.zsmul (toIcoDiv hturn 0 x) y
  exact (congrArg f (toIcoMod_add_toIcoDiv_zsmul hturn 0 x)).symm.trans H

theorem vb_periodic_bound {f : ℝ→ℝ} (hc : Continuous f) (hp : Periodic f turn) :
    ∃ C : ℝ,1≤C ∧ ∀ x, |f x|≤C := by
  have hturn : 0<turn := by unfold turn; positivity
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f:=f) (s:=Icc 0 turn) hc.continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun x=>?_⟩
  rw [vb_periodic_toIco f hp x]
  exact (hC _ (Ico_subset_Icc_self (toIcoMod_mem_Ico' hturn x))).trans (le_max_right _ _)

theorem vb_periodic_pos_lower {f : ℝ→ℝ} (hc : Continuous f) (hp : Periodic f turn) (hf : ∀ x,0<f x) :
    ∃ m : ℝ,0<m ∧ ∀ x,m≤f x := by
  have hturn : 0<turn := by unfold turn; positivity
  obtain ⟨p,hpI,hmin⟩ := isCompact_Icc.exists_isMinOn (s:=Icc (0:ℝ) turn) ⟨0,⟨le_rfl,hturn.le⟩⟩ hc.continuousOn
  refine ⟨f p,hf p,fun x=>?_⟩
  rw [vb_periodic_toIco f hp x]
  exact hmin (Ico_subset_Icc_self (toIcoMod_mem_Ico' hturn x))

theorem vb_real_deriv_periodic {f : ℝ→ℝ} (hd : Differentiable ℝ f) (hp : Periodic f turn) :
    Periodic (deriv f) turn := by
  intro x
  have H : HasDerivAt (fun z : ℝ=>z+turn) 1 x := (hasDerivAt_id x).add_const turn
  have A := (hd (x+turn)).hasDerivAt.comp x H
  have h : (f ∘ fun z=>z+turn)=f := funext hp
  rw [h] at A
  simpa using A.unique (hd x).hasDerivAt

theorem vb_real_lipschitz_bound {f : ℝ→ℝ} (hd : Differentiable ℝ f) {C : ℝ}
    (hC : ∀ x, |deriv f x|≤C) (x y : ℝ) :
    |f y-f x|≤C*|y-x| :=
  Convex.norm_image_sub_le_of_norm_deriv_le (fun z _=>hd z) (fun z _=>hC z) convex_univ (mem_univ x) (mem_univ y)

#print axioms vb_periodic_bound
#print axioms vb_periodic_pos_lower
#print axioms vb_real_lipschitz_bound
end VirasoroFull
