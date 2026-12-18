import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Real Set Function
open scoped Topology
noncomputable section
namespace RobinInterval

def evenCurve (x : ℝ) : ℝ := x * tan x
def oddCurve (x : ℝ) : ℝ := -x * cos x / sin x

theorem evenCurve_hasDerivAt {x : ℝ} (h : cos x ≠ 0) :
    HasDerivAt evenCurve (tan x + x/(cos x)^2) x := by
  have H := (hasDerivAt_id x).mul (hasDerivAt_tan h)
  convert H using 1
  simp only [id_eq,one_mul,div_eq_mul_inv,one_mul]

theorem oddCurve_hasDerivAt {x : ℝ} (h : sin x ≠ 0) :
    HasDerivAt oddCurve (-cos x/sin x + x/(sin x)^2) x := by
  have H := (((hasDerivAt_id x).neg.mul (hasDerivAt_cos x)).div (hasDerivAt_sin x) h)
  convert H using 1
  simp only [Pi.neg_apply,Pi.mul_apply,id_eq]
  field_simp
  nlinarith only [congrArg (fun u : ℝ => x*u) (sin_sq_add_cos_sq x)]

theorem evenCurve_strictMono : StrictMonoOn evenCurve (Ico 0 (π/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro x hx
    have hc : 0<cos x := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hx.1],hx.2⟩
    exact (evenCurve_hasDerivAt hc.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hc : 0<cos x := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hx.1],hx.2⟩
    rw [(evenCurve_hasDerivAt hc.ne').deriv]
    exact add_pos_of_nonneg_of_pos (tan_nonneg_of_nonneg_of_le_pi_div_two hx.1.le hx.2.le)
      (div_pos hx.1 (sq_pos_of_ne_zero hc.ne'))

theorem oddCurve_strictMono : StrictMonoOn oddCurve (Ico (π/2) π) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro x hx
    have hc : 0<sin x := sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos,hx.1]) hx.2
    exact (oddCurve_hasDerivAt hc.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hxp : 0<x := by linarith [Real.pi_pos,hx.1]
    have hd : 0<sin x := sin_pos_of_pos_of_lt_pi hxp hx.2
    have hc : cos x ≤ 0 := by
      have H := strictAntiOn_cos (show π/2 ∈ Icc (0:ℝ) π from ⟨by positivity,by linarith [Real.pi_pos]⟩)
        (show x ∈ Icc (0:ℝ) π from ⟨hxp.le,hx.2.le⟩) hx.1
      simpa [cos_pi_div_two] using H.le
    rw [(oddCurve_hasDerivAt hd.ne').deriv]
    exact add_pos_of_nonneg_of_pos (div_nonneg (neg_nonneg.mpr hc) hd.le)
      (div_pos hxp (sq_pos_of_ne_zero hd.ne'))

theorem evenRoot_exists {η : ℝ} (hη : 0<η) :
    ∃! x, x∈Ioo 0 (π/2) ∧ evenCurve x=η := by
  let F := fun x : ℝ => x*sin x-η*cos x
  have hF : Continuous F := (continuous_id.mul continuous_sin).sub (continuous_const.mul continuous_cos)
  have h0 : F 0 < 0 := by simpa [F] using neg_neg_of_pos hη
  have h1 : 0 < F (π/2) := by simp [F,Real.pi_pos]
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (by positivity : (0:ℝ)≤π/2) hF.continuousOn
    (show (0:ℝ) ∈ Icc (F 0) (F (π/2)) from ⟨h0.le,h1.le⟩)
  have hx' : x∈Ioo (0:ℝ) (π/2) := ⟨lt_of_le_of_ne hx.1 (fun h => h0.ne (h ▸ hz)),
    lt_of_le_of_ne hx.2 (fun h => h1.ne' (h ▸ hz))⟩
  have hc := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos,hx'.1],hx'.2⟩)
  have he : evenCurve x = η := by
    unfold evenCurve
    rw [tan_eq_sin_div_cos,← mul_div_assoc]
    exact (div_eq_iff hc.ne').mpr (sub_eq_zero.mp hz)
  exact ⟨x,⟨hx',he⟩,fun y hy =>
    evenCurve_strictMono.injOn ⟨hy.1.1.le,hy.1.2⟩ ⟨hx'.1.le,hx'.2⟩ (hy.2.trans he.symm)⟩

theorem oddRoot_exists {η : ℝ} (hη : 0<η) :
    ∃! x, x∈Ioo (π/2) π ∧ oddCurve x=η := by
  let F := fun x : ℝ => -x*cos x-η*sin x
  have hF : Continuous F := (continuous_id.neg.mul continuous_cos).sub (continuous_const.mul continuous_sin)
  have h0 : F (π/2) < 0 := by simpa [F] using neg_neg_of_pos hη
  have h1 : 0 < F π := by simp [F,Real.pi_pos]
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] : π/2≤π) hF.continuousOn
    (show (0:ℝ) ∈ Icc (F (π/2)) (F π) from ⟨h0.le,h1.le⟩)
  have hx' : x∈Ioo (π/2) π := ⟨lt_of_le_of_ne hx.1 (fun h => h0.ne (h ▸ hz)),
    lt_of_le_of_ne hx.2 (fun h => h1.ne' (h ▸ hz))⟩
  have hc := sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos,hx'.1]) hx'.2
  have he : oddCurve x = η := (div_eq_iff hc.ne').mpr (sub_eq_zero.mp hz)
  exact ⟨x,⟨hx',he⟩,fun y hy =>
    oddCurve_strictMono.injOn ⟨hy.1.1.le,hy.1.2⟩ ⟨hx'.1.le,hx'.2⟩ (hy.2.trans he.symm)⟩

#print axioms evenRoot_exists
#print axioms oddRoot_exists
end RobinInterval
