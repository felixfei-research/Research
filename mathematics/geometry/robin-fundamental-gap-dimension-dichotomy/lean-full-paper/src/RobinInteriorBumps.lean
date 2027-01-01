import RobinEnergyMassCompact
import Mathlib.Analysis.Calculus.BumpFunction.Basic

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 2000000

def robinBumpSpacing (r : ℝ) (N : ℕ) : ℝ := r/(2*((N:ℝ)+1))
def robinBumpCenter (c e : Point dim) (r : ℝ) {N : ℕ} (i : Fin N) :=
  c+((i.val:ℝ)*robinBumpSpacing r N) • e
def robinBump (c e : Point dim) (r : ℝ) (hr : 0<r) {N : ℕ} (i : Fin N) :
    ContDiffBump (robinBumpCenter c e r i) where
  rIn := robinBumpSpacing r N/4
  rOut := robinBumpSpacing r N/2
  rIn_pos := by unfold robinBumpSpacing;positivity
  rIn_lt_rOut := by
    have H : 0<robinBumpSpacing r N := by unfold robinBumpSpacing;positivity
    linarith

theorem robin_bump_center_dist (c e : Point dim) (he : ‖e‖=1) (r : ℝ) (hr : 0<r)
    {N : ℕ} (i j : Fin N) :
    dist (robinBumpCenter c e r i) (robinBumpCenter c e r j) =
      |(i.val:ℝ)-(j.val:ℝ)| * robinBumpSpacing r N := by
  rw [dist_eq_norm]
  unfold robinBumpCenter
  rw [show c+((i.val:ℝ)*robinBumpSpacing r N)•e-(c+((j.val:ℝ)*robinBumpSpacing r N)•e)=
      (((i.val:ℝ)-(j.val:ℝ))*robinBumpSpacing r N)•e by
    rw [add_sub_add_left_eq_sub,←sub_smul,sub_mul]]
  rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<robinBumpSpacing r N by unfold robinBumpSpacing;positivity)]

theorem robin_bump_center_inside (c e : Point dim) (he : ‖e‖=1) (r : ℝ) (hr : 0<r)
    {N : ℕ} (i : Fin N) :
    dist (robinBumpCenter c e r i) c+robinBumpSpacing r N/2<r := by
  rw [dist_eq_norm]
  unfold robinBumpCenter
  rw [add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (by unfold robinBumpSpacing;positivity)]
  unfold robinBumpSpacing
  have hi : (i.val:ℝ)<N := by exact_mod_cast i.isLt
  have H : 0<2*((N:ℝ)+1) := by positivity
  apply (mul_lt_mul_iff_right₀ H).mp
  field_simp
  nlinarith

theorem robin_bump_support (D : Region dim) {c e : Point dim} (he : ‖e‖=1)
    {r : ℝ} (hr : 0<r) (hBall : ball c r⊆D.carrier) {N : ℕ} (i : Fin N) :
    tsupport (robinBump c e r hr i) ⊆ D.carrier := by
  intro x hx
  apply hBall
  rw [(robinBump c e r hr i).tsupport_eq] at hx
  have H : dist x (robinBumpCenter c e r i)≤robinBumpSpacing r N/2 := hx
  exact (dist_triangle _ _ _).trans_lt (by linarith [robin_bump_center_inside c e he r hr i])

theorem robin_bump_kronecker (c e : Point dim) (he : ‖e‖=1) (r : ℝ) (hr : 0<r)
    {N : ℕ} (i j : Fin N) :
    robinBump c e r hr i (robinBumpCenter c e r j)=if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    exact (robinBump c e r hr i).one_of_mem_closedBall (by rw [mem_closedBall,dist_self]; exact (robinBump c e r hr i).rIn_pos.le)
  · rw [if_neg h]
    have hD : robinBumpSpacing r N/2≤dist (robinBumpCenter c e r j) (robinBumpCenter c e r i) := by
      rw [robin_bump_center_dist c e he r hr j i]
      have hdiff : 1≤|(j.val:ℝ)-(i.val:ℝ)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt|hgt
        · have H : i.val + 1≤j.val := by omega
          have H' : (i.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast H
          rw [abs_of_nonneg (by linarith : 0≤(j.val:ℝ)-(i.val:ℝ))]
          linarith
        · have H : j.val + 1 ≤ i.val := by omega
          have H' : (j.val:ℝ) + 1 ≤ (i.val:ℝ) := by exact_mod_cast H
          rw [abs_of_nonpos (by linarith : (j.val:ℝ)-(i.val:ℝ)≤0)]
          linarith
      have hp : 0<robinBumpSpacing r N := by unfold robinBumpSpacing;positivity
      nlinarith [mul_le_mul_of_nonneg_right hdiff hp.le]
    exact (robinBump c e r hr i).zero_of_le_dist hD

#print axioms robin_bump_center_dist
#print axioms robin_bump_support
#print axioms robin_bump_kronecker
end RobinFull
