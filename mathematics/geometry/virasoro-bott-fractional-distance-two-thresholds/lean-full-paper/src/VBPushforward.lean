import VBFourierSplit
import IntrinsicCriticalPathBalance
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroCollapse VirasoroDistance

def vbPush (g : SmoothLift) (f : ℝ→ℂ) (x : ℝ) : ℂ :=
  ((deriv g.f (g.inv x):ℝ):ℂ)*f (g.inv x)

theorem vb_push_smooth (g : SmoothLift) {f : ℝ→ℂ} (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (vbPush g f) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.mp g.smooth).2).comp g.smoothInv).mul (hs.comp g.smoothInv)

theorem vb_push_periodic (g : SmoothLift) {f : ℝ→ℂ} (hp : Periodic f period) :
    Periodic (vbPush g f) period := by
  intro x
  unfold vbPush
  change _ = (↑(deriv g.f (g.inv x)):ℂ)*f (g.inv x)
  have hI : g.inv (x+period)=g.inv x+period := by
    apply g.leftInv.injective
    change g.f (g.inv (x+turn))=g.f (g.inv x+turn)
    rw [g.rightInv,g.equivariant,g.rightInv]
  rw [hI,show deriv g.f (g.inv x+period)=deriv g.f (g.inv x) from g.jac_periodic _,hp]

theorem vb_push_on_lift (g : SmoothLift) (f : ℝ→ℂ) (x : ℝ) :
    vbPush g f (g.f x)=((deriv g.f x:ℝ):ℂ)*f x := by simp [vbPush,g.leftInv x]

theorem vb_push_deriv_on_lift (g : SmoothLift) {f : ℝ→ℂ} (hs : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (vbPush g f) (g.f x) = deriv f x + ((deriv (deriv g.f) x / deriv g.f x:ℝ):ℂ)*f x := by
  have h1 := ((vb_push_smooth g hs).differentiable (by simp) (g.f x)).hasDerivAt.scomp x
    ((g.smooth.differentiable (by simp) x).hasDerivAt)
  have h2 := (((contDiff_infty_iff_deriv.mp g.smooth).2.differentiable (by simp) x).hasDerivAt.ofReal_comp).mul
    ((hs.differentiable (by simp) x).hasDerivAt)
  have he : (vbPush g f ∘ g.f)=(fun x=>((deriv g.f x:ℝ):ℂ)*f x) := funext (vb_push_on_lift g f)
  rw [he] at h1
  have H := h1.unique h2
  rw [Complex.real_smul] at H
  have hJ : ((deriv g.f x:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (g.jacPos x).ne'
  push_cast
  apply (mul_left_cancel₀ hJ)
  rw [H]
  field_simp [hJ]
  ring

theorem vb_push_add (g : SmoothLift) (f h : ℝ→ℂ) (x : ℝ) :
    vbPush g (fun y=>f y+h y) x=vbPush g f x+vbPush g h x := by simp [vbPush,mul_add]

theorem vb_push_bounds (g : SmoothLift) : ∃ C : ℝ,1≤C ∧ ∀ x∈Icc (0:ℝ) period,
    deriv g.f x≤C ∧ |deriv (deriv g.f) x / deriv g.f x|≤C := by
  have hcont : Continuous (fun x=>deriv (deriv g.f) x / deriv g.f x) :=
    ((contDiff_infty_iff_deriv.mp g.smooth).2.continuous_deriv (by simp)).div g.jac_cont (fun x=>(g.jacPos x).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f:=deriv g.f) (s:=Icc (0:ℝ) period) g.jac_cont.continuousOn
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (f:=fun x=>deriv (deriv g.f) x / deriv g.f x) (s:=Icc (0:ℝ) period) hcont.continuousOn
  refine ⟨max 1 (max C D),le_max_left _ _,fun x hx=>?_⟩
  exact ⟨(le_abs_self _).trans ((hC x hx).trans ((le_max_left _ _).trans (le_max_right _ _))),
    (hD x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem vb_L2_pullback (g : SmoothLift) {f : ℝ→ℂ} (hc : Continuous f) (hp : Periodic f period) :
    vbL2 f=(∫ x in (0:ℝ)..period, ‖f (g.f x)‖^2*deriv g.f x)/period := by
  unfold vbL2
  congr 1
  symm
  exact VirasoroCritical.periodic_lift_change_of_variables g.f (deriv g.f) (fun x=>‖f x‖^2)
    (fun x=>(g.smooth.differentiable (by simp) x).hasDerivAt) g.jac_cont g.equivariant
    (hc.norm.pow 2) (fun x=>congrArg (fun z:ℂ=>‖z‖^2) (hp x))

#print axioms vb_push_deriv_on_lift
#print axioms vb_push_bounds
#print axioms vb_L2_pullback
end VirasoroFull
