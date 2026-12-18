import BGKEnergyOrbit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Distribution.SchwartzSpace

noncomputable section
namespace BGKEnergyOrbit
open Filter Set
open scoped Topology

def branch (g : ℝ → ℝ) (sign z : ℝ) := g (sign*Real.sqrt (2*z))
def branchD (g : ℝ → ℝ) (sign z : ℝ) :=
  if z≤0 then 0 else deriv g (sign*Real.sqrt (2*z))*sign/Real.sqrt (2*z)

theorem branch_plateau {g : ℝ → ℝ} {q : ℝ} (hq : 0<q)
    (hflat : ∀ v, |v|<q → g v=g 0)
    {sign z : ℝ} (hs : |sign|=1) (hz : z<q^2/2) :
    branch g sign z=g 0 := by
  unfold branch
  apply hflat
  rw [abs_mul,hs,one_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_lt' hq).2 (by linarith)

theorem branch_derivative {g : ℝ → ℝ} {q : ℝ} (hq : 0<q)
    (hflat : ∀ v, |v|<q → g v=g 0) (hd : Differentiable ℝ g)
    {sign : ℝ} (hs : |sign|=1) (z : ℝ) :
    HasDerivAt (branch g sign) (branchD g sign z) z := by
  by_cases hz : z≤0
  · have hnear : branch g sign =ᶠ[𝓝 z] fun _ => g 0 := by
      filter_upwards [Iio_mem_nhds (show z<q^2/2 by nlinarith [sq_pos_of_pos hq])] with w hw
      exact branch_plateau hq hflat hs hw
    rw [branchD,if_pos hz]
    exact (hasDerivAt_const z (g 0)).congr_of_eventuallyEq hnear
  · have hy : 0<2*z := by linarith
    have d := ((hasDerivAt_id z).const_mul 2).sqrt hy.ne'
    have D := (hd _).hasDerivAt.comp z (d.const_mul sign)
    rw [branchD,if_neg hz]
    unfold branch
    convert D using 1
    simp only [id_eq]
    field_simp
    <;> ring

theorem signed_profile_recovery (g : ℝ → ℝ) (v : ℝ) :
    branch g (if v<0 then -1 else 1) (v^2/2)=g v := by
  unfold branch
  rw [show 2*(v^2/2)=v^2 by ring,Real.sqrt_sq_eq_abs]
  split_ifs with H
  · simp [abs_of_neg H]
  · simp [abs_of_nonneg (le_of_not_gt H)]

end BGKEnergyOrbit
