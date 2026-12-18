import BGKBranchSecond

noncomputable section
namespace BGKEnergyOrbit
open Set Filter
open scoped Topology SchwartzMap

def signedBranchDD (g : ℝ → ℝ) (y v : ℝ) : ℝ :=
  branchDD g (if v<0 then -1 else 1) (v^2/2-y)

theorem signed_y_second (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (y v : ℝ) :
    HasDerivAt (fun y => signedBranchD g y v) (-signedBranchDD g y v) y := by
  have B := branch_second_derivative g hq hf (s := if v<0 then -1 else 1)
    (by split_ifs <;> norm_num) (v^2/2-y)
  have T := B.comp y ((hasDerivAt_const y (v^2/2)).sub (hasDerivAt_id y))
  simpa [signedBranchD,signedBranchDD,Function.comp_def] using T

theorem signed_D_velocity (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (y v : ℝ) (hy : |y|<q^2/4) :
    HasDerivAt (signedBranchD g y) (signedBranchDD g y v*v) v := by
  by_cases hvr : v=0
  · subst v
    have hsmall : {w : ℝ | w^2/2-y < q^2/2} ∈ 𝓝 (0:ℝ) :=
      IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const)
        (by simp; nlinarith [neg_abs_le y,sq_pos_of_pos hq])
    have E : signedBranchD g y =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
      filter_upwards [hsmall] with w hw
      exact (branchD_vanish_near_plateau hq hf (by split_ifs <;> norm_num) hw).1
    simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq E
  · have B := branch_second_derivative g hq hf (s := if v<0 then -1 else 1)
      (by split_ifs <;> norm_num) (v^2/2-y)
    have D : HasDerivAt (fun w : ℝ => w^2/2-y) v v := by
      convert (((hasDerivAt_id v).pow 2).div_const 2).sub_const y using 1 <;> simp [id] <;> ring
    have He : signedBranchD g y =ᶠ[𝓝 v]
        ((branchD g (if v<0 then -1 else 1)) ∘ fun w : ℝ => w^2/2-y) := by
      rcases lt_or_gt_of_ne hvr with h|h
      · filter_upwards [Iio_mem_nhds h] with w hw
        exact by simp [signedBranchD,h,show w<0 from hw]
      · filter_upwards [Ioi_mem_nhds h] with w hw
        exact by simp [signedBranchD,h.not_gt,(show 0<w from hw).not_gt]
    exact (B.comp v D).congr_of_eventuallyEq He

theorem vv_jet (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (y v : ℝ) (hy : |y|<q^2/4) :
    HasDerivAt (deriv (signedBranch g y))
      (signedBranchDD g y v*v^2 + signedBranchD g y v) v := by
  rw [show deriv (signedBranch g y) = fun v => signedBranchD g y v*v from
    funext (fun v => (signed_velocity_deriv hq hf g.differentiable y v hy).deriv)]
  convert (signed_D_velocity g hq hf y v hy).mul (hasDerivAt_id v) using 1
  simp only [id_eq,mul_one]; ring

theorem xx_jet (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) {φ D : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (D x) x) (x v a : ℝ) (hd : HasDerivAt D a x) :
    HasDerivAt (deriv (fun x => signedBranch g (φ x) v))
      (signedBranchDD g (φ x) v*(D x)^2 - signedBranchD g (φ x) v*a) x := by
  have Y : deriv (fun x => signedBranch g (φ x) v) = fun x => -signedBranchD g (φ x) v*D x :=
    funext (fun x => ((signed_y_deriv hq hf g.differentiable (φ x) v).comp x (hφ x)).deriv)
  rw [Y]
  convert (((signed_y_second g hq hf (φ x) v).comp x (hφ x)).neg.mul hd) using 1
  simp only [Function.comp_def,Pi.neg_apply]; ring

theorem xv_jet (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) {φ D : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (D x) x) (x v : ℝ) (hy : |φ x|<q^2/4) :
    HasDerivAt (fun v => deriv (fun x => signedBranch g (φ x) v) x)
      (-signedBranchDD g (φ x) v*v*D x) v := by
  have Y : (fun v => deriv (fun x => signedBranch g (φ x) v) x) =
      fun v => -signedBranchD g (φ x) v*D x :=
    funext (fun v => ((signed_y_deriv hq hf g.differentiable (φ x) v).comp x (hφ x)).deriv)
  rw [Y]
  simpa only [Pi.neg_apply,neg_mul] using (signed_D_velocity g hq hf (φ x) v hy).neg.mul_const (D x)
end BGKEnergyOrbit
