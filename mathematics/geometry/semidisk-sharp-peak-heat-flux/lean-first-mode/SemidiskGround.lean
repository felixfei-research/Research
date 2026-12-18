import SemidiskDifferential
import SemidiskPeak
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace SemidiskModel
open Set Filter Function MeasureTheory
open scoped ContDiff Topology

def dx (f : Point → ℝ) (p : Point) : ℝ := fderiv ℝ f p (1,0)
def dy (f : Point → ℝ) (p : Point) : ℝ := fderiv ℝ f p (0,1)

theorem dx_hasDerivAt {f : Point → ℝ} {x y : ℝ} (h : DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun t => f (t,y)) (dx f (x,y)) x := by
  exact h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

theorem dy_hasDerivAt {f : Point → ℝ} {x y : ℝ} (h : DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun t => f (x,t)) (dy f (x,y)) y := by
  exact h.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

theorem dx_cont {f : Point → ℝ} (h : ContDiff ℝ 1 f) : Continuous (dx f) := by
  exact ((contDiff_one_iff_fderiv.mp h).2.clm_apply continuous_const)

theorem dy_cont {f : Point → ℝ} (h : ContDiff ℝ 1 f) : Continuous (dy f) := by
  exact ((contDiff_one_iff_fderiv.mp h).2.clm_apply continuous_const)

theorem integral_deriv_compact {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x, deriv g x) = 0 := by
  have HI : Integrable (deriv g) :=
    ((contDiff_one_iff_deriv.mp hg).2).integrable_of_hasCompactSupport hc.deriv
  have U : Iic (0:ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [← setIntegral_univ, ← U, setIntegral_union (Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi HI.integrableOn HI.integrableOn,
    hc.integral_Iic_deriv_eq hg 0,hc.integral_Ioi_deriv_eq hg 0,add_neg_cancel]

theorem integral_dx_compact {f : Point → ℝ} (h : ContDiff ℝ 1 f) (c : HasCompactSupport f) :
    (∫ p : Point, dx f p) = 0 := by
  have CD : HasCompactSupport (dx f) := c.fderiv_apply ℝ (1,0)
  have HI : Integrable (dx f) := (dx_cont h).integrable_of_hasCompactSupport CD
  change (∫ p : Point, dx f p ∂(volume.prod volume)) = 0
  rw [integral_prod_symm _ HI]
  have E (y : ℝ) : (∫ x, dx f (x,y)) = 0 := by
    let g (x : ℝ) := f (x,y)
    have hg : ContDiff ℝ 1 g := h.comp (contDiff_id.prodMk contDiff_const)
    have hc : HasCompactSupport g := by
      apply (c.image continuous_fst).of_isClosed_subset isClosed_closure
      apply closure_minimal _ (c.image continuous_fst).isClosed
      intro x hx
      exact ⟨(x,y), subset_closure hx,rfl⟩
    have D : ∀ x, deriv g x = dx f (x,y) := fun x =>
      (dx_hasDerivAt (h.differentiable le_rfl (x,y))).deriv
    simp_rw [← D]
    exact integral_deriv_compact hg hc
  simp_rw [E,integral_zero]

theorem integral_dy_compact {f : Point → ℝ} (h : ContDiff ℝ 1 f) (c : HasCompactSupport f) :
    (∫ p : Point, dy f p) = 0 := by
  have CD : HasCompactSupport (dy f) := c.fderiv_apply ℝ (0,1)
  have HI : Integrable (dy f) := (dy_cont h).integrable_of_hasCompactSupport CD
  change (∫ p : Point, dy f p ∂(volume.prod volume)) = 0
  rw [integral_prod _ HI]
  have E (x : ℝ) : (∫ y, dy f (x,y)) = 0 := by
    let g (y : ℝ) := f (x,y)
    have hg : ContDiff ℝ 1 g := h.comp (contDiff_const.prodMk contDiff_id)
    have hc : HasCompactSupport g := by
      apply (c.image continuous_snd).of_isClosed_subset isClosed_closure
      apply closure_minimal _ (c.image continuous_snd).isClosed
      intro y hy
      exact ⟨(x,y), subset_closure hy,rfl⟩
    have D : ∀ y, deriv g y = dy f (x,y) := fun y =>
      (dy_hasDerivAt (h.differentiable le_rfl (x,y))).deriv
    simp_rw [← D]
    exact integral_deriv_compact hg hc
  simp_rw [E,integral_zero]

theorem isOpen_domain (R : ℝ) : IsOpen (domain R) := by
  have h : Continuous radius := by unfold radius; fun_prop
  exact (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt h continuous_const)

theorem mode_contDiffAt_of_radius_pos (k : ℝ) {p : Point} (hp : 0 < radius p) :
    ContDiffAt ℝ ∞ (mode k) p := by
  have hR : ContDiffAt ℝ ∞ radius p := by
    unfold radius
    apply ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt
    have V : 0 < p.1^2+p.2^2 := by
      by_contra! B
      exact hp.ne' (Real.sqrt_eq_zero_of_nonpos B)
    exact V.ne'
  rw [show mode k = (fun p : Point => p.2 * profile k (radius p)) from
    funext fun p => mode_eq_y_profile k p.1 p.2]
  unfold profile
  exact contDiffAt_snd.mul (((j1_smooth.contDiffAt).comp p (contDiffAt_const.mul hR)).div hR hp.ne')

/-- Extension by zero of a smooth expression multiplied by a supported smooth test. -/
theorem supported_mul_contDiff {Ω : Set Point} (hΩ : IsOpen Ω) {v f : Point → ℝ}
    {n : WithTop ℕ∞}
    (hv : ContDiffOn ℝ n v Ω) (hf : ContDiff ℝ n f)
    (hs : tsupport f ⊆ Ω) :
    ContDiff ℝ n (fun p => f p*v p) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases H : p ∈ Ω
  · exact hf.contDiffAt.mul ((hv p H).contDiffAt (hΩ.mem_nhds H))
  · have hS : p ∉ tsupport f := fun h => H (hs h)
    have E : (fun q => f q*v q) =ᶠ[𝓝 p] (fun _ => 0) := by
      have SClosed : IsClosed (tsupport f) := isClosed_closure
      filter_upwards [SClosed.isOpen_compl.mem_nhds hS] with q hq
      rw [image_eq_zero_of_notMem_tsupport (f:=f) hq,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq E

#print axioms integral_dx_compact
#print axioms mode_contDiffAt_of_radius_pos
