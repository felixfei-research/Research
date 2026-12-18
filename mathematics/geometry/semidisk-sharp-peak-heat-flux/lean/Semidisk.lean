import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
open Filter Set
open scoped Topology
namespace Semidisk
def W (A J Ap Jp : ℝ → ℝ) (r : ℝ) := r*(J r*Ap r-Jp r*A r)
theorem wronskian (A J Ap Jp : ℝ → ℝ) (r c a j : ℝ)
    (ha : HasDerivAt A (Ap r) r) (hj : HasDerivAt J (Jp r) r)
    (ha' : HasDerivAt Ap a r) (hj' : HasDerivAt Jp j r)
    (he : Jp r+r*j+c*J r=0) :
    HasDerivAt (W A J Ap Jp) (J r*(Ap r+r*a+c*A r)) r := by
  convert (hasDerivAt_id r).mul ((hj.mul ha').sub (hj'.mul ha)) using 1
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply, one_mul]
  linear_combination (A r)*he
theorem from_right_limit {f : ℝ → ℝ} {R L : ℝ}
    (hm : MonotoneOn f (Ioo 0 R)) (hlim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 L)) :
    ∀ r ∈ Ioo 0 R, L ≤ f r := by
  intro r hr
  apply le_of_tendsto hlim
  have ht : ∀ᶠ s : ℝ in 𝓝[>] 0, s < r :=
    (show ∀ᶠ s : ℝ in 𝓝 0, s < r from Iio_mem_nhds hr.1).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,ht] with s hs hsr
  exact hm ⟨hs,hsr.trans hr.2⟩ hr hsr.le
theorem radial_comparison (A J Ap Jp App Jpp : ℝ → ℝ) (k R g : ℝ)
    (hp : ∀ r ∈ Ioo 0 R, 0 < J r)
    (ha : ∀ r ∈ Ioo 0 R, HasDerivAt A (Ap r) r)
    (hj : ∀ r ∈ Ioo 0 R, HasDerivAt J (Jp r) r)
    (ha' : ∀ r ∈ Ioo 0 R, HasDerivAt Ap (App r) r)
    (hj' : ∀ r ∈ Ioo 0 R, HasDerivAt Jp (Jpp r) r)
    (hs : ∀ r ∈ Ioo 0 R, 0 ≤ Ap r+r*App r+(k^2*r-r⁻¹)*A r)
    (he : ∀ r ∈ Ioo 0 R, Jp r+r*Jpp r+(k^2*r-r⁻¹)*J r=0)
    (hw : Tendsto (W A J Ap Jp) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hlim : Tendsto (fun r => A r/J r) (𝓝[>] (0:ℝ)) (𝓝 (Real.pi*g/k))) :
    MonotoneOn (fun r => A r/J r) (Ioo 0 R) ∧
    ∀ r ∈ Ioo 0 R, (Real.pi*g/k)*J r ≤ A r := by
  have hd r (hr : r ∈ Ioo 0 R) := wronskian A J Ap Jp r (k^2*r-r⁻¹) (App r) (Jpp r)
      (ha r hr) (hj r hr) (ha' r hr) (hj' r hr) (he r hr)
  have hm : MonotoneOn (W A J Ap Jp) (Ioo 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
    · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro r hr
      rw [(hd r hr).deriv]
      exact mul_nonneg (hp r hr).le (hs r hr)
  have hpair r (hr : r ∈ Ioo 0 R) := (ha r hr).div (hj r hr) (hp r hr).ne'
  have hq : MonotoneOn (fun r => A r/J r) (Ioo 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
    · exact fun r hr => (hpair r hr).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun r hr => (hpair r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro r hr
      change 0 ≤ deriv (A / J) r
      rw [(hpair r hr).deriv]
      have hh := from_right_limit hm hw r hr
      have hh' : 0 ≤ J r*Ap r-Jp r*A r := nonneg_of_mul_nonneg_right hh hr.1
      apply div_nonneg _ (sq_nonneg _)
      simpa [mul_comm] using hh'
  exact ⟨hq,fun r hr => (le_div_iff₀ (hp r hr)).1 (from_right_limit hq hlim r hr)⟩
end Semidisk
#print axioms Semidisk.wronskian
#print axioms Semidisk.radial_comparison
