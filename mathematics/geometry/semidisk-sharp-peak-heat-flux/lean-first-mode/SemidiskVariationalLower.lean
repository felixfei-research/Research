import SemidiskGround

noncomputable section
namespace SemidiskModel
open Set Filter Function MeasureTheory
open scoped ContDiff Topology

def testEnergy (f : Point → ℝ) (p : Point) := (dx f p)^2+(dy f p)^2

theorem mode_smoothOn (k R : ℝ) : ContDiffOn ℝ ∞ (mode k) (domain R) :=
  fun p hp => (mode_contDiffAt_of_radius_pos k (radius_pos_of_y_pos hp.1)).contDiffWithinAt

theorem modeX_smoothOn (k R : ℝ) :
    ContDiffOn ℝ 1 (fun p => modeX k p.1 p.2) (domain R) := by
  have D : ContDiffOn ℝ 1 (dx (mode k)) (domain R) := fun p hp => by
    have C := (mode_contDiffAt_of_radius_pos k (radius_pos_of_y_pos hp.1)).fderiv_right
      (show (1:WithTop ℕ∞)+1 ≤ ∞ from WithTop.coe_le_coe.mpr (by trivial))
    exact (C.clm_apply contDiffAt_const).contDiffWithinAt
  apply D.congr
  rintro ⟨x,y⟩ hp
  have H := (mode_contDiffAt_of_radius_pos k (radius_pos_of_y_pos hp.1)).differentiableAt (by simp)
  exact (mode_hasDerivX k (radius_pos_of_y_pos hp.1)).unique (dx_hasDerivAt H)

theorem modeY_smoothOn (k R : ℝ) :
    ContDiffOn ℝ 1 (fun p => modeY k p.1 p.2) (domain R) := by
  have D : ContDiffOn ℝ 1 (dy (mode k)) (domain R) := fun p hp => by
    have C := (mode_contDiffAt_of_radius_pos k (radius_pos_of_y_pos hp.1)).fderiv_right
      (show (1:WithTop ℕ∞)+1 ≤ ∞ from WithTop.coe_le_coe.mpr (by trivial))
    exact (C.clm_apply contDiffAt_const).contDiffWithinAt
  apply D.congr
  rintro ⟨x,y⟩ hp
  have H := (mode_contDiffAt_of_radius_pos k (radius_pos_of_y_pos hp.1)).differentiableAt (by simp)
  exact (mode_hasDerivY k (radius_pos_of_y_pos hp.1)).unique (dy_hasDerivAt H)

/-- Every compactly supported smooth Dirichlet test on the actual planar semidisk obeys
the sharp Rayleigh lower bound. Geometry and the Helmholtz equation are not inputs. -/
theorem actual_dirichlet_lower {k j : ℝ} (hk : 0<k) (hFirst : ∀ r ∈ Ioo 0 j, 0<j1 r)
    {f : Point → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ domain (j/k)) :
    k^2*(∫ p : Point, (f p)^2) ≤ ∫ p : Point, testEnergy f p := by
  let Ω := domain (j/k)
  let g (p : Point) := (f p)^2
  let X (p : Point) := g p * (modeX k p.1 p.2 / mode k p)
  let Y (p : Point) := g p * (modeY k p.1 p.2 / mode k p)
  have Cg : ContDiff ℝ 1 g := hf.pow 2
  have cg : HasCompactSupport g := by
    apply hc.mono'
    intro p hp
    contrapose! hp
    simp [image_eq_zero_of_notMem_tsupport (f:=f) hp,g]
  have sg : tsupport g ⊆ tsupport f := by
    apply closure_mono
    intro p hp
    contrapose! hp
    simp [notMem_support.mp hp,g]
  have CX : ContDiff ℝ 1 X := supported_mul_contDiff (isOpen_domain _) ((modeX_smoothOn k _).div
    ((mode_smoothOn k _).of_le (by norm_num))
    (fun p hp => (mode_positive_of_firstRoot hk hFirst p hp).ne')) Cg (sg.trans hs)
  have CY : ContDiff ℝ 1 Y := supported_mul_contDiff (isOpen_domain _) ((modeY_smoothOn k _).div
    ((mode_smoothOn k _).of_le (by norm_num))
    (fun p hp => (mode_positive_of_firstRoot hk hFirst p hp).ne')) Cg (sg.trans hs)
  have cX : HasCompactSupport X := cg.mul_right
  have cY : HasCompactSupport Y := cg.mul_right
  have pI : Integrable (fun p : Point => k^2*(f p)^2) :=
    ((continuous_const.mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport (cg.mul_left))
  have cdx : HasCompactSupport (dx f) := hc.fderiv_apply ℝ (1,0)
  have cdy : HasCompactSupport (dy f) := hc.fderiv_apply ℝ (0,1)
  have csx : HasCompactSupport (fun p => (dx f p)^2) := by simpa only [pow_two] using cdx.mul_right (f':=dx f)
  have csy : HasCompactSupport (fun p => (dy f p)^2) := by simpa only [pow_two] using cdy.mul_right (f':=dy f)
  have eI : Integrable (testEnergy f) :=
    (((dx_cont hf).pow 2).integrable_of_hasCompactSupport csx).add
      (((dy_cont hf).pow 2).integrable_of_hasCompactSupport csy)
  have dI : Integrable (fun p => dx X p + dy Y p) :=
    ((dx_cont CX).integrable_of_hasCompactSupport (cX.fderiv_apply ℝ (1,0))).add
      ((dy_cont CY).integrable_of_hasCompactSupport (cY.fderiv_apply ℝ (0,1)))
  have dx0 := integral_dx_compact CX cX
  have dy0 := integral_dy_compact CY cY
  have hp (p : Point) : k^2*(f p)^2 + (dx X p + dy Y p) ≤ testEnergy f p := by
    by_cases hp : p ∈ Ω
    · obtain ⟨x,y⟩ := p
      let z : Point := (x,y)
      have hR := radius_pos_of_y_pos hp.1
      have nz := (mode_positive_of_firstRoot hk hFirst z hp).ne'
      have dfx := dx_hasDerivAt (hf.differentiable le_rfl z)
      have dfy := dy_hasDerivAt (hf.differentiable le_rfl z)
      have DX := (dfx.pow 2).mul ((modeX_hasDerivX k hR).div (mode_hasDerivX k hR) nz)
      have DY := (dfy.pow 2).mul ((modeY_hasDerivY k hR).div (mode_hasDerivY k hR) nz)
      have ex : dx X z = _ := (dx_hasDerivAt (CX.differentiable le_rfl z)).unique DX
      have ey : dy Y z = _ := (dy_hasDerivAt (CY.differentiable le_rfl z)).unique DY
      have PDE := model_pointwise_helmholtz k hR
      change k^2*(f z)^2 + (dx X z + dy Y z) ≤ (dx f z)^2 + (dy f z)^2
      rw [ex,ey]
      norm_num only [Pi.pow_apply,Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      simp only [← pow_two]
      have E : k^2*(f z)^2 +
          (2*f z*dx f z*(modeX k x y/mode k z) + (f z)^2 *
            ((modeXX k x y*mode k z - (modeX k x y)^2)/(mode k z)^2) +
           (2*f z*dy f z*(modeY k x y/mode k z) + (f z)^2 *
            ((modeYY k x y*mode k z - (modeY k x y)^2)/(mode k z)^2))) =
          (dx f z)^2 + (dy f z)^2 -
          ((dx f z - f z*modeX k x y/mode k z)^2 +
            (dy f z - f z*modeY k x y/mode k z)^2) := by
        field_simp
        linear_combination (f z)^2 * mode k z * PDE
      dsimp only [z] at E ⊢
      rw [E]
      linarith only [sq_nonneg (dx f z - f z*modeX k x y/mode k z),
        sq_nonneg (dy f z - f z*modeY k x y/mode k z)]
    · have out : p ∉ tsupport f := fun e => hp (hs e)
      have XF : tsupport X ⊆ tsupport f := tsupport_mul_subset_left.trans sg
      have YF : tsupport Y ⊆ tsupport f := tsupport_mul_subset_left.trans sg
      have xf := fderiv_of_notMem_tsupport ℝ (fun hx => out (XF hx))
      have yf := fderiv_of_notMem_tsupport ℝ (fun hy => out (YF hy))
      simp only [image_eq_zero_of_notMem_tsupport (f:=f) out, zero_pow (by decide : (2:ℕ)≠0),
        mul_zero,dx,dy,xf,yf, ContinuousLinearMap.zero_apply,add_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have B := integral_mono (pI.add dI) eI hp
  change (∫ p : Point, k^2*(f p)^2 + (dx X p + dy Y p)) ≤ ∫ p : Point, testEnergy f p at B
  rw [integral_add pI dI, integral_add
    ((dx_cont CX).integrable_of_hasCompactSupport (cX.fderiv_apply ℝ (1,0)))
    ((dy_cont CY).integrable_of_hasCompactSupport (cY.fderiv_apply ℝ (0,1))),
    dx0,dy0, add_zero,add_zero,integral_const_mul] at B
  exact B

#print axioms actual_dirichlet_lower
