import TricomiJets
open Real Set Filter
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

def qarg (r : ℝ) := (9/2:ℝ) / r^3
def trArg (r : ℝ) := (2/9:ℝ)*r^3
def posA := scaledSmoothU (1/6) (1/6)
def negA := scaledSmoothU (7/6) (-5/6)
def posH (r : ℝ) := r * tricomi (1/6) (1/6) (trArg r)
def negHRadius (r : ℝ) := r * exp (-trArg r) * tricomi (7/6) (-5/6) (trArg r)

def posB (q : ℝ) := posA q / (posA q/2-3*q*deriv posA q)
def negB (q : ℝ) := negA q / ((3+5/2*q)*negA q+3*q^2*deriv negA q)

theorem qarg_deriv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt qarg (-3*qarg r/r) r := by
  have H := (hasDerivAt_const r (9/2:ℝ)).div ((hasDerivAt_id r).pow 3) (by simpa using pow_ne_zero 3 hr)
  convert H using 1
  simp only [id_eq,Pi.pow_apply,qarg]
  field_simp
  ring

theorem scaledSmoothU_smooth {a c : ℝ} (ha : 0<a) (hc : c≤1) :
    ContDiff ℝ ∞ (scaledSmoothU a c) := by
  apply contDiff_iff_iteratedDeriv.mpr
  constructor
  · intro n hn; rw [scaledSmoothU_iteratedDeriv ha hc]
    exact continuous_iff_continuousAt.mpr (fun x => (jet_hasDerivAt ha hc n x).continuousAt)
  · intro n hn; rw [scaledSmoothU_iteratedDeriv ha hc]
    exact fun x => (jet_hasDerivAt ha hc n x).differentiableAt

theorem posA_smooth : ContDiff ℝ ∞ posA := scaledSmoothU_smooth (by norm_num) (by norm_num)
theorem negA_smooth : ContDiff ℝ ∞ negA := scaledSmoothU_smooth (by norm_num) (by norm_num)

theorem posA_zero : posA 0 = 1 := by
  unfold posA
  rw [scaledSmoothU_matches _ _ le_rfl]
  exact scaledU_zero _ _ (by norm_num)

theorem negA_zero : negA 0 = 1 := by
  unfold negA
  rw [scaledSmoothU_matches _ _ le_rfl]
  exact scaledU_zero _ _ (by norm_num)

theorem posA_first : deriv posA 0 = 1/36 := by
  unfold posA
  rw [scaledSmoothU_deriv_zero (by norm_num) (by norm_num)]
  norm_num

theorem negA_first : deriv negA 0 = -35/36 := by
  unfold negA
  rw [scaledSmoothU_deriv_zero (by norm_num) (by norm_num)]
  norm_num

theorem qarg_tendsto : Tendsto qarg atTop (𝓝 0) := by
  have H : Tendsto (fun r : ℝ => r^3) atTop atTop := tendsto_pow_atTop (by norm_num)
  simpa [qarg,div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp H).const_mul (9/2:ℝ)

theorem posB_germ : ContDiffAt ℝ ∞ posB 0 := by
  unfold posB
  apply posA_smooth.contDiffAt.div
  · exact (posA_smooth.div_const 2).sub
      ((contDiff_const.mul contDiff_id).mul (contDiff_infty_iff_deriv.mp posA_smooth).2) |>.contDiffAt
  · rw [posA_zero]; norm_num

theorem negB_germ : ContDiffAt ℝ ∞ negB 0 := by
  unfold negB
  apply negA_smooth.contDiffAt.div
  · exact (((contDiff_const.add (contDiff_const.mul contDiff_id)).mul negA_smooth).add
      ((contDiff_const.mul (contDiff_id.pow 2)).mul (contDiff_infty_iff_deriv.mp negA_smooth).2)).contDiffAt
  · rw [negA_zero]; norm_num

theorem posB_first : deriv posB 0 = 1/3 := by
  let D := fun q : ℝ => posA q/2-3*q*deriv posA q
  have hA := (posA_smooth.differentiable (by simp) 0).hasDerivAt
  have hDD := ((contDiff_infty_iff_deriv.mp posA_smooth).2.differentiable (by simp) 0).hasDerivAt
  have hD : HasDerivAt D (-5/72) 0 := by
    have H := (hA.div_const 2).sub (((hasDerivAt_id (0:ℝ)).const_mul 3).mul hDD)
    convert H using 1
    norm_num [posA_first]
  have D0 : D 0 = 1/2 := by norm_num [D,posA_zero]
  have H := hA.div hD (by rw [D0]; norm_num)
  change deriv (posA / D) 0 = _
  rw [H.deriv,D0,posA_zero,posA_first]; norm_num

theorem negB_zero : negB 0 = 1/3 := by norm_num [negB,negA_zero]

#print axioms posB_first
end XuSchwarz
