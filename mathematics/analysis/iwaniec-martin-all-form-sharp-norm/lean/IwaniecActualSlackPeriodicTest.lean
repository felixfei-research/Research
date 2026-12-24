import IwaniecActualPeriodicAverage
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Literal slack cutoff χ(z) in the actual periodic test class. At and
outside the cutoff radius, both χ and its differential vanish, including
the exact boundary. The cutoff is the smooth transition of squared norm,
not a supplied pointwise test support hypothesis. -/
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

def actualSlackCutoff (S : ℝ) (z : E) : ℝ :=
  Real.smoothTransition (S^2-‖z‖^2)

theorem actualSmoothTransition_deriv_zero (x : ℝ) (hx : x≤0) :
    deriv Real.smoothTransition x=0 := by
  have hmin : IsLocalMin Real.smoothTransition x := by
    apply IsMinOn.isLocalMin (s:=Set.univ) _ (by simp)
    intro y hy
    rw [Real.smoothTransition.zero_of_nonpos hx]
    exact Real.smoothTransition.nonneg _
  exact hmin.deriv_eq_zero

theorem actualSlackCutoff_zero_and_deriv (S : ℝ) (z v : E) (hS:0≤S)
    (hz : S≤‖z‖) :
    actualSlackCutoff S z=0 ∧
      (deriv Real.smoothTransition (S^2-‖z‖^2))*(-(2*⟪z,v⟫))=0 := by
  have h := (sq_le_sq₀ hS (norm_nonneg _)).mpr hz
  exact ⟨Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),
    by rw [actualSmoothTransition_deriv_zero _ (sub_nonpos.mpr h),zero_mul]⟩

theorem actualSlackCutoff_pos (S : ℝ) (z : E) (h : ‖z‖<S) :
    0<actualSlackCutoff S z := by
  apply Real.smoothTransition.pos_of_pos
  nlinarith only [h,norm_nonneg z,mul_pos (sub_pos.mpr h) (show 0<S+‖z‖ by linarith only [h,norm_nonneg z])]

def actualSlackJet (S : ℝ) (z v : E) : ℝ :=
  deriv Real.smoothTransition (S^2-‖z‖^2)*(-(2*⟪z,v⟫))

theorem actualSlackJet_continuous (S : ℝ) : Continuous (fun p : E×E=>actualSlackJet S p.1 p.2) := by
  unfold actualSlackJet
  apply Continuous.mul
  · exact (Real.smoothTransition.contDiff (n:=1)).continuous_deriv_one.comp
      (continuous_const.sub (continuous_norm.comp continuous_fst |>.pow 2))
  · exact (continuous_const.mul (continuous_fst.inner continuous_snd)).neg

theorem actualSlackCutoff_path_derivative (S : ℝ) (z : ℝ→E) (v : E) (t : ℝ)
    (hz : HasDerivAt z v t) :
    HasDerivAt (fun t=>actualSlackCutoff S (z t)) (actualSlackJet S (z t) v) t := by
  have hnorm := hz.norm_sq
  have hw := hnorm.const_sub (S^2)
  have houter : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (S^2-‖z t‖^2))
    (S^2-‖z t‖^2) := (Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) |>.differentiableAt |>.hasDerivAt
  exact houter.comp t hw

def actualSlackTest (S : ℝ) (z : ActualTorusC1Test d E) (φ : ActualTorusC1Test d U) :
    ActualTorusC1Test d U where
  value := ⟨fun q=>actualSlackCutoff S (z.value q) • φ.value q,
    (Real.smoothTransition.continuous.comp (continuous_const.sub (z.value.continuous.norm.pow 2))).smul φ.value.continuous⟩
  jet j := ⟨fun q=>actualSlackCutoff S (z.value q) • φ.jet j q+
          actualSlackJet S (z.value q) (z.jet j q) • φ.value q,
    ((Real.smoothTransition.continuous.comp (continuous_const.sub (z.value.continuous.norm.pow 2))).smul
      (φ.jet j).continuous).add (((actualSlackJet_continuous S).comp
        (z.value.continuous.prodMk (z.jet j).continuous)).smul φ.value.continuous)⟩
  derivative x j := by
    have hz := z.derivative x j
    have hφ := φ.derivative x j
    have hd := actualSlackCutoff_path_derivative S _ _ 0 hz
    convert hd.fun_smul hφ using 1 <;> simp [actualSlackCutoff,actualSlackJet]

theorem actualSlackTest_zero_outside (S : ℝ) (hS : 0≤S)
    (z : ActualTorusC1Test d E) (φ : ActualTorusC1Test d U) (q : ActualTorus d)
    (hq : S≤‖z.value q‖) :
    (actualSlackTest S z φ).value q=0 ∧
      ∀ j,(actualSlackTest S z φ).jet j q=0 := by
  constructor
  · change actualSlackCutoff S (z.value q) • φ.value q=0
    rw [(actualSlackCutoff_zero_and_deriv S (z.value q) (0:E) hS hq).1,zero_smul]
  · intro j
    change actualSlackCutoff S (z.value q) • φ.jet j q+actualSlackJet S (z.value q) (z.jet j q) • φ.value q=0
    obtain ⟨h1,h2⟩ := actualSlackCutoff_zero_and_deriv S (z.value q) (z.jet j q) hS hq
    unfold actualSlackJet
    rw [h1,h2,zero_smul,zero_smul,add_zero]

#print axioms IwaniecMartin.actualSmoothTransition_deriv_zero
#print axioms IwaniecMartin.actualSlackCutoff_zero_and_deriv
#print axioms IwaniecMartin.actualSlackCutoff_pos
#print axioms IwaniecMartin.actualSlackCutoff_path_derivative
#print axioms IwaniecMartin.actualSlackTest_zero_outside
end IwaniecMartin

