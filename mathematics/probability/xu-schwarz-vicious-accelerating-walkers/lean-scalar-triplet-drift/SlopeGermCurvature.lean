import TricomiSlopes

open Real Set Filter
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

def posG (B : ℝ → ℝ) (r : ℝ) := r * B (qarg r)
def negG (B : ℝ → ℝ) (r : ℝ) := (9/2:ℝ) / r^2 * B (qarg r)

theorem posG_deriv {B : ℝ → ℝ} {r : ℝ} (hr : r≠0)
    (hB : DifferentiableAt ℝ B (qarg r)) :
    HasDerivAt (posG B) (B (qarg r)-3*qarg r*deriv B (qarg r)) r := by
  have H := (hasDerivAt_id r).mul (hB.hasDerivAt.comp r (qarg_deriv hr))
  convert H using 1
  simp [Function.comp_apply]
  field_simp
  <;> ring

theorem posG_curvature_formula {B : ℝ → ℝ} {r : ℝ} (hr : r≠0)
    (hB : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ B (qarg x))
    (hB1 : DifferentiableAt ℝ B (qarg r)) (hB2 : DifferentiableAt ℝ (deriv B) (qarg r)) :
    deriv (deriv (posG B)) r =
      (qarg r/r)*(6*deriv B (qarg r)+9*qarg r*deriv (deriv B) (qarg r)) := by
  have HE : (fun x => B (qarg x)-3*qarg x*deriv B (qarg x)) =ᶠ[𝓝 r] deriv (posG B) := by
    filter_upwards [hB,isOpen_ne.mem_nhds hr] with x h1 h2 using (posG_deriv h2 h1).deriv.symm
  have H1 := hB1.hasDerivAt.comp r (qarg_deriv hr)
  have H2 := hB2.hasDerivAt.comp r (qarg_deriv hr)
  have HD := H1.sub (((qarg_deriv hr).const_mul 3).mul H2)
  rw [(HD.congr_of_eventuallyEq HE.symm).deriv]
  simp only [Function.comp_apply]
  ring

theorem negG_deriv {B : ℝ → ℝ} {r : ℝ} (hr : r≠0)
    (hB : DifferentiableAt ℝ B (qarg r)) :
    HasDerivAt (negG B) ((9/2:ℝ)/r^3 * (-2*B (qarg r)-3*qarg r*deriv B (qarg r))) r := by
  have H := ((hasDerivAt_const r (9/2:ℝ)).div ((hasDerivAt_id r).pow 2)
    (by simpa using pow_ne_zero 2 hr)).mul (hB.hasDerivAt.comp r (qarg_deriv hr))
  convert H using 1
  simp only [id_eq,Function.comp_apply,Pi.pow_apply,Pi.div_apply]
  field_simp
  <;> ring

theorem negG_curvature_formula {B : ℝ → ℝ} {r : ℝ} (hr : r≠0)
    (hB : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ B (qarg x))
    (hB1 : DifferentiableAt ℝ B (qarg r)) (hB2 : DifferentiableAt ℝ (deriv B) (qarg r)) :
    deriv (deriv (negG B)) r =
      (9/2:ℝ)/r^4*(6*B (qarg r)+24*qarg r*deriv B (qarg r) +
        9*(qarg r)^2*deriv (deriv B) (qarg r)) := by
  have HE : (fun x => qarg x * (-2*B (qarg x)-3*qarg x*deriv B (qarg x))) =ᶠ[𝓝 r] deriv (negG B) := by
    filter_upwards [hB,isOpen_ne.mem_nhds hr] with x h1 h2 using (negG_deriv h2 h1).deriv.symm
  have H1 := hB1.hasDerivAt.comp r (qarg_deriv hr)
  have H2 := hB2.hasDerivAt.comp r (qarg_deriv hr)
  have HD := (qarg_deriv hr).mul ((H1.const_mul (-2)).sub (((qarg_deriv hr).const_mul 3).mul H2))
  rw [(HD.congr_of_eventuallyEq HE.symm).deriv]
  simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply]
  unfold qarg
  field_simp
  <;> ring

theorem germ_deriv {B : ℝ → ℝ} {x : ℝ} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n B x) {m : WithTop ℕ∞} (hm : m+1≤n) :
    ContDiffAt ℝ m (deriv B) x := by
  have F := h.fderiv_right hm
  have H := F.clm_apply (contDiffAt_const (c := (1:ℝ)))
  simpa only [fderiv_deriv] using H

private theorem qarg_eventually_smooth {B : ℝ → ℝ} (h : ContDiffAt ℝ ∞ B 0) :
    ∀ᶠ r in atTop, ∀ᶠ x in 𝓝 r, ContDiffAt ℝ 2 B (qarg x) := by
  have he := (h.of_le (by change ((2:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top : (2:WithTop ℕ∞) ≤ ∞)).eventually (by norm_cast)
  have hhet : ∀ᶠ r in atTop, qarg r ∈ interior {x | ContDiffAt ℝ 2 B x} :=
    qarg_tendsto.eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr he))
  filter_upwards [hhet,eventually_gt_atTop (0:ℝ)] with r hr hpos
  exact ((qarg_deriv hpos.ne').continuousAt.tendsto.eventually (isOpen_interior.mem_nhds hr)).mono
    (fun _ hx => interior_subset hx)

theorem posG_eventually_curvature : ∀ᶠ r in atTop, 0 < deriv (deriv (posG posB)) r := by
  have hp := qarg_eventually_smooth posB_germ
  have h1 : Tendsto (fun r => deriv posB (qarg r)) atTop (𝓝 (1/3)) := by
    rw [← posB_first]
    exact (germ_deriv posB_germ (by exact_mod_cast (show (0:ℕ∞)+1≤⊤ from le_top) : (0:WithTop ℕ∞)+1≤∞)).continuousAt.tendsto.comp qarg_tendsto
  have h2 : Tendsto (fun r => deriv (deriv posB) (qarg r)) atTop
      (𝓝 (deriv (deriv posB) 0)) :=
    (germ_deriv (germ_deriv posB_germ (by change ((1:ℕ∞):WithTop ℕ∞)+((1:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞); rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top : (1:WithTop ℕ∞)+1≤∞))
      (by norm_num : (0:WithTop ℕ∞)+1≤1)).continuousAt.tendsto.comp qarg_tendsto
  have hd : Tendsto (fun r => 6*deriv posB (qarg r)+9*qarg r*deriv (deriv posB) (qarg r))
      atTop (𝓝 (2:ℝ)) := by
    convert (h1.const_mul 6).add ((qarg_tendsto.const_mul 9).mul h2) using 1 <;> norm_num
  filter_upwards [hp, eventually_gt_atTop (0:ℝ), hd.eventually_const_lt (by norm_num : (0:ℝ)<2)] with r hr hpos hd'
  have hh := hr.self_of_nhds
  have h1' : DifferentiableAt ℝ posB (qarg r) := hh.differentiableAt (by decide)
  have h2' : DifferentiableAt ℝ (deriv posB) (qarg r) :=
    (germ_deriv hh (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiableAt (by decide)
  rw [posG_curvature_formula hpos.ne' (hr.mono fun _ hx => hx.differentiableAt (by decide)) h1' h2']
  exact mul_pos (div_pos (by unfold qarg; positivity) hpos) hd'

theorem negG_eventually_curvature : ∀ᶠ r in atTop, 0 < deriv (deriv (negG negB)) r := by
  have hp := qarg_eventually_smooth negB_germ
  have h0 : Tendsto (fun r => negB (qarg r)) atTop (𝓝 (1/3)) := by
    rw [← negB_zero]
    exact negB_germ.continuousAt.tendsto.comp qarg_tendsto
  have h1 := (germ_deriv negB_germ (by exact_mod_cast (show (0:ℕ∞)+1≤⊤ from le_top) : (0:WithTop ℕ∞)+1≤∞)).continuousAt.tendsto.comp qarg_tendsto
  have h2 := (germ_deriv (germ_deriv negB_germ (by change ((1:ℕ∞):WithTop ℕ∞)+((1:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞); rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top : (1:WithTop ℕ∞)+1≤∞))
      (by norm_num : (0:WithTop ℕ∞)+1≤1)).continuousAt.tendsto.comp qarg_tendsto
  have hd : Tendsto (fun r => 6*negB (qarg r)+24*qarg r*deriv negB (qarg r) +
        9*(qarg r)^2*deriv (deriv negB) (qarg r)) atTop (𝓝 (2:ℝ)) := by
    convert ((h0.const_mul 6).add ((qarg_tendsto.const_mul 24).mul h1)).add
      (((qarg_tendsto.pow 2).const_mul 9).mul h2) using 1 <;> norm_num
  filter_upwards [hp,eventually_gt_atTop (0:ℝ),hd.eventually_const_lt (by norm_num : (0:ℝ)<2)] with r hr hpos hd'
  have hh := hr.self_of_nhds
  have h1' : DifferentiableAt ℝ negB (qarg r) := hh.differentiableAt (by decide)
  have h2' : DifferentiableAt ℝ (deriv negB) (qarg r) :=
    (germ_deriv hh (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiableAt (by decide)
  rw [negG_curvature_formula hpos.ne' (hr.mono fun _ hx => hx.differentiableAt (by decide)) h1' h2']
  exact mul_pos (by positivity) hd'

#print axioms posG_eventually_curvature
#print axioms negG_eventually_curvature
end XuSchwarz
