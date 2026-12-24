import IwaniecActualPeriodicHodgeLimit
import IwaniecActualFourierContactUniqueness

/-! Actual Fourier exterior modes close under d, and d²=0 follows
from the physical exterior anticommutation. Hence every differential
of a Fourier mode lies in the very distributional kernel defining the
Hilbert gauge, not a postulated algebraic kernel. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Complex UnitAddTorus
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

def actualModeFrequency (k : d→ℤ) (j : d) : ℝ := 2 * Real.pi * (k j : ℝ)

def actualModeExterior (B : d→U→L[ℝ]U) (k : d→ℤ) (v : U) : U :=
  ∑ j,actualModeFrequency k j • B j v

theorem actualModeExterior_zero_square (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,B i (B j v)+B j (B i v)=0) (k : d→ℤ) (v : U) :
    actualModeExterior B k (actualModeExterior B k v)=0 := by
  let w := actualModeFrequency k
  let A (i j : d) := (w i * w j) • B i (B j v)
  have hsum : actualModeExterior B k (actualModeExterior B k v)=∑ i,∑ j,A i j := by
    unfold actualModeExterior
    simp only [map_sum,map_smul,Finset.smul_sum,smul_smul]
    rfl
  rw [hsum]
  have hsym (i j : d) : A i j + A j i=0 := by
    dsimp [A]
    rw [mul_comm (w j) (w i),←smul_add,hB,smul_zero]
  have hz : (∑ i,∑ j,A i j)+(∑ i,∑ j,A i j)=0 := by
    nth_rewrite 2 [Finset.sum_comm]
    rw [←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,hsym,Finset.sum_const_zero]
  have h2 : (2:ℝ) • (∑ i,∑ j,A i j)=0 := by rw [two_smul]; exact hz
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem actualFourier_real_jet (k : d→ℤ) (v : U) (j : d) (q : ActualTorus d) :
    (actualFourierRealTest k v).jet j q =
      (-(actualModeFrequency k j)*(mFourier k q).im) • v := by
  change ((actualFourierSlope k j * mFourier k q).re) • v=_
  congr 1
  simp [actualFourierSlope,actualModeFrequency,Complex.mul_re,Complex.mul_im]
  

theorem actualFourier_imag_jet (k : d→ℤ) (v : U) (j : d) (q : ActualTorus d) :
    (actualFourierImagTest k v).jet j q =
      (actualModeFrequency k j*(mFourier k q).re) • v := by
  change ((actualFourierSlope k j * mFourier k q).im) • v=_
  congr 1
  simp [actualFourierSlope,actualModeFrequency,Complex.mul_re,Complex.mul_im]
  

theorem actualFourier_real_exterior (B : d→U→L[ℝ]U) (k : d→ℤ) (v : U) :
    actualExteriorContinuous B (actualFourierRealTest k v)=
      (actualFourierImagTest k (-actualModeExterior B k v)).value := by
  ext q
  change (∑ j,B j ((actualFourierRealTest k v).jet j q))=
    (mFourier k q).im • (-actualModeExterior B k v)
  simp only [actualFourier_real_jet,map_smul,actualModeExterior,smul_neg,Finset.smul_sum,smul_smul,
    ←Finset.sum_neg_distrib,←neg_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_mul,mul_comm ((mFourier k q).im),neg_mul]

theorem actualFourier_imag_exterior (B : d→U→L[ℝ]U) (k : d→ℤ) (v : U) :
    actualExteriorContinuous B (actualFourierImagTest k v)=
      (actualFourierRealTest k (actualModeExterior B k v)).value := by
  ext q
  change (∑ j,B j ((actualFourierImagTest k v).jet j q))=
    (mFourier k q).re • actualModeExterior B k v
  simp only [actualFourier_imag_jet,map_smul,actualModeExterior,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem actualFourier_real_exterior_kernel (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,B i (B j v)+B j (B i v)=0) (k : d→ℤ) (v : U) :
    torusContinuousL2 (actualExteriorContinuous B (actualFourierRealTest k v))∈
      weakExteriorKernel μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) := by
  rw [actualFourier_real_exterior,actualPeriodicKernel_iff]
  intro φ
  rw [←actual_periodic_exterior_pairing,actualFourier_imag_exterior]
  have hz : actualModeExterior B k (-actualModeExterior B k v)=0 := by
    simp only [actualModeExterior,map_neg,map_smul,smul_neg,Finset.sum_neg_distrib]
    change -(actualModeExterior B k (actualModeExterior B k v))=0
    rw [actualModeExterior_zero_square B hB,neg_zero]
  rw [hz]
  have he : (actualFourierRealTest k (0:U)).value=0 := by ext q; simp [actualFourierRealTest]
  rw [he,map_zero,inner_zero_right]

theorem actualFourier_imag_exterior_kernel (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,B i (B j v)+B j (B i v)=0) (k : d→ℤ) (v : U) :
    torusContinuousL2 (actualExteriorContinuous B (actualFourierImagTest k v))∈
      weakExteriorKernel μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) := by
  rw [actualFourier_imag_exterior,actualPeriodicKernel_iff]
  intro φ
  rw [←actual_periodic_exterior_pairing,actualFourier_real_exterior,actualModeExterior_zero_square B hB,neg_zero]
  have he : (actualFourierImagTest k (0:U)).value=0 := by ext q; simp [actualFourierImagTest]
  rw [he,map_zero,inner_zero_right]

#print axioms IwaniecMartin.actualModeExterior_zero_square
#print axioms IwaniecMartin.actualFourier_real_exterior
#print axioms IwaniecMartin.actualFourier_imag_exterior
#print axioms IwaniecMartin.actualFourier_real_exterior_kernel
#print axioms IwaniecMartin.actualFourier_imag_exterior_kernel
end IwaniecMartin
