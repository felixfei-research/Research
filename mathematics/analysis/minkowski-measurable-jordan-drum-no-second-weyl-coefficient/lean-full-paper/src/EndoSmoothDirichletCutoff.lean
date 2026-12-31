import EndoModeJet
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def endoCutSlope (n : ℕ) : ℝ := (n:ℝ)+1
def endoLeftCut (n : ℕ) (x : ℝ) : ℝ := Real.smoothTransition (endoCutSlope n*x-1)
def endoRightCut (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := endoLeftCut n (a-x)
def endoDirCut (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := endoLeftCut n x*endoRightCut a n x

theorem endo_cut_slope_pos (n : ℕ) : 0<endoCutSlope n := by unfold endoCutSlope;positivity

theorem endo_leftCut_smooth (n : ℕ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (endoLeftCut n) := by
  unfold endoLeftCut
  exact Real.smoothTransition.contDiff.comp (by fun_prop)
theorem endo_dirCut_smooth (a : ℝ) (n : ℕ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (endoDirCut a n) := by
  unfold endoDirCut endoRightCut
  exact (endo_leftCut_smooth n).mul ((endo_leftCut_smooth n).comp (by fun_prop))

theorem endo_dirCut_bounds (a : ℝ) (n : ℕ) (x : ℝ) : 0≤endoDirCut a n x ∧ endoDirCut a n x≤1 := by
  unfold endoDirCut endoRightCut endoLeftCut
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem endo_dirCut_tsupport (a : ℝ) (n : ℕ) :
    tsupport (endoDirCut a n)⊆Icc (endoCutSlope n)⁻¹ (a-(endoCutSlope n)⁻¹) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : endoDirCut a n x≠0 := hx
  have hn := endo_cut_slope_pos n
  constructor
  · by_contra! h
    apply hx'
    unfold endoDirCut endoLeftCut
    rw [Real.smoothTransition.zero_of_nonpos,zero_mul]
    have H := mul_lt_mul_of_pos_left h hn
    rw [mul_inv_cancel₀ hn.ne'] at H
    linarith
  · by_contra! h
    apply hx'
    unfold endoDirCut endoRightCut endoLeftCut
    have H : a-x<(endoCutSlope n)⁻¹ := by linarith
    have HH := mul_lt_mul_of_pos_left H hn
    rw [mul_inv_cancel₀ hn.ne'] at HH
    rw [Real.smoothTransition.zero_of_nonpos (x:=endoCutSlope n*(a-x)-1) (by linarith),mul_zero]

theorem endo_dirCut_eventually_one (a : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) a) :
    ∀ᶠ n in atTop, endoDirCut a n =ᶠ[𝓝 x] (1:ℝ→ℝ) := by
  have ht : Tendsto endoCutSlope atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (4/x),ht.eventually_ge_atTop (4/(a-x))] with n h1 h2
  have hx' : 0<a-x := sub_pos.mpr hx.2
  filter_upwards [Ioo_mem_nhds (show x/2<x by linarith [hx.1]) (show x<(x+a)/2 by linarith [hx.2])] with y hy
  unfold endoDirCut endoRightCut endoLeftCut
  have H1 : 4≤endoCutSlope n*x := (div_le_iff₀ hx.1).mp h1
  have H2 : 4≤endoCutSlope n*(a-x) := (div_le_iff₀ hx').mp h2
  have Hy := mul_lt_mul_of_pos_left hy.1 (endo_cut_slope_pos n)
  have Hy' := mul_lt_mul_of_pos_left (show (a-x)/2<a-y by linarith [hy.2]) (endo_cut_slope_pos n)
  have hleft : 1≤endoCutSlope n*y-1 := by nlinarith
  have hright : 1≤endoCutSlope n*(a-y)-1 := by nlinarith
  rw [Real.smoothTransition.one_of_one_le hleft,Real.smoothTransition.one_of_one_le hright,mul_one]
  rfl

#print axioms endo_dirCut_smooth
#print axioms endo_dirCut_tsupport
#print axioms endo_dirCut_eventually_one
end EndoConnected
