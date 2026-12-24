import IwaniecActualPeriodicContactLimit
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Real and imaginary parts of genuine torus Fourier monomials are
actual periodic C¹ tests with exact directional jets, not abstract
dense smooth test interfaces. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

def actualFourierSlope (k : d→ℤ) (j : d) : ℂ :=
  2*Real.pi*Complex.I*(k j:ℂ)

theorem actualFourier_fold_formula (k : d→ℤ) (x : d→ℝ) :
    UnitAddTorus.mFourier k (actualTorusFold x) =
      Complex.exp (∑ j,actualFourierSlope k j*(x j:ℂ)) := by
  unfold UnitAddTorus.mFourier actualFourierSlope actualTorusFold
  rw [Complex.exp_sum]
  simp only [ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one]

theorem actualFourier_lifted_derivative (k : d→ℤ) (x : d→ℝ) (j : d) :
    HasDerivAt (fun t : ℝ=>UnitAddTorus.mFourier k
      (actualTorusFold (x+t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))))
      (actualFourierSlope k j * UnitAddTorus.mFourier k (actualTorusFold x)) 0 := by
  let C : ℂ := ∑ i,actualFourierSlope k i*(x i:ℂ)
  let D := actualFourierSlope k j
  have hEq (t : ℝ) : UnitAddTorus.mFourier k
      (actualTorusFold (x+t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))) =
      Complex.exp (C+D*(t:ℂ)) := by
    rw [actualFourier_fold_formula]
    congr 1
    dsimp [C,D]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,mul_add,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  have hD := ((hasDerivAt_id (0:ℝ)).ofReal_comp.const_mul D).const_add C
  have h := hD.cexp
  have he : (fun t : ℝ=>UnitAddTorus.mFourier k
      (actualTorusFold (x+t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)))) =
      (fun t : ℝ=>Complex.exp (C+D*(t:ℂ))) := funext hEq
  rw [he,actualFourier_fold_formula]
  convert h using 1 <;> simp [C,D,mul_comm]

def actualFourierRealTest (k : d→ℤ) (v : U) : ActualTorusC1Test d U where
  value := ⟨fun x=>(UnitAddTorus.mFourier k x).re • v,
    (Complex.continuous_re.comp (UnitAddTorus.mFourier k).continuous).smul continuous_const⟩
  jet j := ⟨fun x=>(actualFourierSlope k j*UnitAddTorus.mFourier k x).re • v,
    (Complex.continuous_re.comp (continuous_const.mul (UnitAddTorus.mFourier k).continuous)).smul continuous_const⟩
  derivative x j := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (actualFourier_lifted_derivative k x j)
    exact h.smul_const v

def actualFourierImagTest (k : d→ℤ) (v : U) : ActualTorusC1Test d U where
  value := ⟨fun x=>(UnitAddTorus.mFourier k x).im • v,
    (Complex.continuous_im.comp (UnitAddTorus.mFourier k).continuous).smul continuous_const⟩
  jet j := ⟨fun x=>(actualFourierSlope k j*UnitAddTorus.mFourier k x).im • v,
    (Complex.continuous_im.comp (continuous_const.mul (UnitAddTorus.mFourier k).continuous)).smul continuous_const⟩
  derivative x j := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (actualFourier_lifted_derivative k x j)
    exact h.smul_const v

#print axioms IwaniecMartin.actualFourier_fold_formula
#print axioms IwaniecMartin.actualFourier_lifted_derivative
#print axioms IwaniecMartin.actualFourierRealTest
#print axioms IwaniecMartin.actualFourierImagTest
end IwaniecMartin

