import EndoDiagonalEnergy
import EndoAxisModes
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

def endoModeFinset (a b : ℝ) (s t : Bool) (E : ℝ) : Finset (ℕ×ℕ) :=
  ((Finset.range (⌊Real.sqrt E/(Real.pi/a)⌋₊+1)).product
      (Finset.range (⌊Real.sqrt E/(Real.pi/b)⌋₊+1))).filter
      (fun k=>endoModeEigenvalue a b s t k≤E)

theorem endo_modeFreq_formula (a : ℝ) (s : Bool) (n : ℕ) :
    endoModeFreq a s n=(Real.pi/a)*((n:ℝ)+if s then 1 else 0) := by
  cases s <;> simp [endoModeFreq,endoFrequency,endoTrigIndex] <;> ring

theorem endo_modeFreq_nonneg {a : ℝ} (ha : 0<a) (s : Bool) (n : ℕ) :
    0≤endoModeFreq a s n := by rw [endo_modeFreq_formula];split <;> positivity

theorem endo_modeFreq_ge {a : ℝ} (ha : 0<a) (s : Bool) (n : ℕ) :
    (Real.pi/a)*(n:ℝ)≤endoModeFreq a s n := by
  rw [endo_modeFreq_formula]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases s <;> simp

theorem endo_modeFinset_mem {a b E : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (k : ℕ×ℕ) :
    k∈endoModeFinset a b s t E ↔ endoModeEigenvalue a b s t k≤E := by
  unfold endoModeFinset
  rw [Finset.mem_filter]
  refine ⟨And.right,fun H=>⟨?_,H⟩⟩
  apply Finset.mem_product.mpr
  rw [Finset.mem_range,Finset.mem_range,Nat.lt_succ_iff,Nat.lt_succ_iff]
  have HE : 0≤E := (by unfold endoModeEigenvalue;positivity : 0≤endoModeEigenvalue a b s t k).trans H
  have HX : (endoModeFreq a s k.1)^2≤E := (le_add_of_nonneg_right (sq_nonneg _)).trans H
  have HY : (endoModeFreq b t k.2)^2≤E := (le_add_of_nonneg_left (sq_nonneg _)).trans H
  constructor
  · apply (Nat.le_floor_iff (by positivity)).mpr
    apply (le_div_iff₀ (by positivity : 0<Real.pi/a)).mpr
    rw [mul_comm]
    exact (endo_modeFreq_ge ha s k.1).trans ((Real.le_sqrt (endo_modeFreq_nonneg ha s k.1) HE).mpr HX)
  · apply (Nat.le_floor_iff (by positivity)).mpr
    apply (le_div_iff₀ (by positivity : 0<Real.pi/b)).mpr
    rw [mul_comm]
    exact (endo_modeFreq_ge hb t k.2).trans ((Real.le_sqrt (endo_modeFreq_nonneg hb t k.2) HE).mpr HY)

theorem endo_modeFinset_DD {a b E : ℝ} (ha : 0<a) (hb : 0<b) :
    endoModeFinset a b true true E=EndoSpray.rectModes (Real.pi/a) (Real.pi/b) E := by
  ext k
  rw [endo_modeFinset_mem ha hb,EndoSpray.mem_rectModes (by positivity) (by positivity)]
  simp [endoModeEigenvalue,endo_modeFreq_formula,EndoSpray.rectEigen]

theorem endo_modeFinset_NN {a b E : ℝ} (ha : 0<a) (hb : 0<b) :
    endoModeFinset a b false false E=neumannModes (Real.pi/a) (Real.pi/b) E := by
  ext k
  rcases k with ⟨i,j⟩
  rw [endo_modeFinset_mem ha hb,mem_neumannModes (by positivity) (by positivity)]
  simp [endoModeEigenvalue,endo_modeFreq_formula]

#print axioms endo_modeFinset_mem
#print axioms endo_modeFinset_DD
#print axioms endo_modeFinset_NN
end EndoConnected
