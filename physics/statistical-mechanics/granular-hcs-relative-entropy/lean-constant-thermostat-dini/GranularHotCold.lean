import GranularUniformAngle

open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace GranularLocal

theorem unit_direction_energy {e : ℝ} (he : 0≤e) (he1 : e≤1)
    (v w : Vel) (n : Impact) :
    ‖v-kick e v w n‖^2+‖w+kick e v w n‖^2 ≤ ‖v‖^2+‖w‖^2 := by
  let q := (1+e)/2
  let z := ⟪v-w,n.val⟫
  have hK : kick e v w n=(q*z) • n.val := rfl
  have hq : 0≤q := by dsimp [q]; linarith
  have hq' : q≤1 := by dsimp [q]; linarith
  have hh : ‖v-kick e v w n‖^2+‖w+kick e v w n‖^2 =
      ‖v‖^2+‖w‖^2-2*q*(1-q)*z^2 := by
    rw [norm_sub_sq_real,norm_add_sq_real,hK,real_inner_smul_right,real_inner_smul_right,
      norm_smul,n.property,mul_one,Real.norm_eq_abs,sq_abs]
    dsimp [z]
    rw [inner_sub_left]
    ring
  rw [hh]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq) (sub_nonneg.mpr hq')) (sq_nonneg z))

theorem realization_scaled_transfer (e : ℝ) (v w : Vel) (u n : UnitSphere)
    {r : ℝ} (hr : 0≤r) (hdir : v-w=r • u.val) :
    kick e v w (impactOfSphere n)=r • kick e u.val 0 (impactOfSphere n) ∧
    v-kick e v w (impactOfSphere n) =
     w + r • (u.val-kick e u.val 0 (impactOfSphere n)) ∧
    ‖v-kick e v w (impactOfSphere n)‖+‖w+kick e v w (impactOfSphere n)‖ ≥
      r*(‖u.val-kick e u.val 0 (impactOfSphere n)‖+‖kick e u.val 0 (impactOfSphere n)‖)-2*‖w‖ := by
  have hk : kick e v w (impactOfSphere n)=r • kick e u.val 0 (impactOfSphere n) := by
    unfold kick
    rw [hdir,sub_zero,real_inner_smul_left,smul_smul]
    congr 1
    ring
  have hv : v-kick e v w (impactOfSphere n)=
      w+r • (u.val-kick e u.val 0 (impactOfSphere n)) := by
    rw [hk,smul_sub,← hdir]
    abel
  refine ⟨hk,hv,?_⟩
  rw [hv,hk]
  have hl (x : Vel) : r*‖x‖-‖w‖ ≤ ‖w+r • x‖ := by
    have hh := norm_sub_le (w+r • x) w
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at hh
    linarith
  linarith only [hl (u.val-kick e u.val 0 (impactOfSphere n)),hl (kick e u.val 0 (impactOfSphere n)),
    mul_add r ‖u.val-kick e u.val 0 (impactOfSphere n)‖ ‖kick e u.val 0 (impactOfSphere n)‖]

end GranularLocal
