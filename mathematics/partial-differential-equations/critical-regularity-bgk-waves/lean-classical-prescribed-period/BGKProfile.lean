import BGKBranches

noncomputable section
namespace BGKEnergyOrbit
open Filter Set
open scoped Topology

def signedBranch (g : ℝ → ℝ) (y v : ℝ) : ℝ :=
  branch g (if v<0 then -1 else 1) (v^2/2-y)
def signedBranchD (g : ℝ → ℝ) (y v : ℝ) : ℝ :=
  branchD g (if v<0 then -1 else 1) (v^2/2-y)

theorem signed_y_deriv {g : ℝ → ℝ} {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (hd : Differentiable ℝ g) (y v : ℝ) :
    HasDerivAt (fun y => signedBranch g y v) (-signedBranchD g y v) y := by
  have B := branch_derivative hq hf hd (sign := if v<0 then -1 else 1)
    (by split_ifs <;> norm_num) (v^2/2-y)
  have T := B.comp y ((hasDerivAt_const y (v^2/2)).sub (hasDerivAt_id y))
  simpa [signedBranch,signedBranchD,Function.comp_def] using T

theorem signed_velocity_deriv {g : ℝ → ℝ} {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (hd : Differentiable ℝ g)
    (y v : ℝ) (hy : |y|<q^2/4) :
    HasDerivAt (signedBranch g y) (signedBranchD g y v*v) v := by
  by_cases hvr : v=0
  · subst v
    have hsmall : {w : ℝ | w^2/2-y < q^2/2} ∈ 𝓝 (0:ℝ) :=
      IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const)
        (by simp; nlinarith [neg_abs_le y,sq_pos_of_pos hq])
    have E : (fun _ : ℝ => g 0) =ᶠ[𝓝 (0:ℝ)] signedBranch g y := by
      filter_upwards [hsmall] with w hw
      exact (branch_plateau hq hf (by split_ifs <;> norm_num) hw).symm
    simpa using (hasDerivAt_const (0:ℝ) (g 0)).congr_of_eventuallyEq E.symm
  · have B := branch_derivative hq hf hd (sign := if v<0 then -1 else 1)
      (by split_ifs <;> norm_num) (v^2/2-y)
    have D : HasDerivAt (fun w : ℝ => w^2/2-y) v v := by
      convert (((hasDerivAt_id v).pow 2).div_const 2).sub_const y using 1 <;> simp [id] <;> ring
    have He : ((branch g (if v<0 then -1 else 1)) ∘ fun w : ℝ => w^2/2-y) =ᶠ[𝓝 v]
        signedBranch g y := by
      rcases lt_or_gt_of_ne hvr with h|h
      · filter_upwards [Iio_mem_nhds h] with w hw
        simp only [mem_Iio] at hw
        simp [signedBranch,Function.comp_def,h,hw]
      · filter_upwards [Ioi_mem_nhds h] with w hw
        simp only [mem_Ioi] at hw
        simp [signedBranch,Function.comp_def,h.not_gt,hw.not_gt]
    exact (B.comp v D).congr_of_eventuallyEq He.symm

theorem actual_Vlasov {g φ E : ℝ → ℝ} {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (hd : Differentiable ℝ g)
    (hφ : ∀ x, HasDerivAt φ (-E x) x) (hb : ∀ x, |φ x|<q^2/4) (x v : ℝ) :
    v*deriv (fun t => signedBranch g (φ t) v) x -
      E x*deriv (signedBranch g (φ x)) v=0 := by
  have H := ((signed_y_deriv hq hf hd (φ x) v).comp x (hφ x)).deriv
  rw [show deriv (fun t => signedBranch g (φ t) v) x = _ from H,
    (signed_velocity_deriv hq hf hd _ _ (hb x)).deriv]
  ring

end BGKEnergyOrbit
