import LiebActualPhysicalRootToHarrimanInput
import LiebActualConcreteLatticeFiller

/-! The literal physical localized root and its Cartesian product jet
inherit compact-C1 approximation strongly in each derivative. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

theorem actual_fixed_real_multiplier_memLp
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (M f : X→ℝ)
    (hM : AEStronglyMeasurable M μ) (hf : MemLp f 2 μ)
    (K : ℝ) (hK : ∀ x,‖M x‖≤K) : MemLp (fun x=>M x*f x) 2 μ := by
  apply hf.of_le_mul (hM.mul hf.aestronglyMeasurable) (c:=K)
  filter_upwards [] with x
  change ‖M x*f x‖≤K*‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

theorem actual_fixed_real_multiplier_strong
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (M : X→ℝ)
    (F : ℕ→X→ℝ) (f : X→ℝ) (hM : AEStronglyMeasurable M μ)
    (hF : ∀ k,MemLp (F k) 2 μ) (hf : MemLp f 2 μ)
    (K : ℝ) (hK : 0≤K) (hBound : ∀ x,‖M x‖≤K)
    (hS : Tendsto (fun k=>∫ x,‖F k x-f x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k=>∫ x,‖M x*F k x-M x*f x‖^2 ∂μ) atTop (𝓝 0) := by
  have hI (k) := (memLp_two_iff_integrable_sq_norm ((hF k).sub hf).aestronglyMeasurable).mp ((hF k).sub hf)
  have hP (k) := actual_fixed_real_multiplier_memLp μ M (F k) hM (hF k) K hBound
  have hp := actual_fixed_real_multiplier_memLp μ M f hM hf K hBound
  have hIP (k) := (memLp_two_iff_integrable_sq_norm ((hP k).sub hp).aestronglyMeasurable).mp ((hP k).sub hp)
  have hB (k) : (∫ x,‖M x*F k x-M x*f x‖^2 ∂μ)≤K^2*(∫ x,‖F k x-f x‖^2 ∂μ) := by
    rw [←integral_const_mul]
    apply integral_mono (hIP k) ((hI k).const_mul _)
    intro x
    change ‖M x*F k x-M x*f x‖^2≤K^2*‖F k x-f x‖^2
    rw [←mul_sub,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hK).mpr (hBound x)) (sq_nonneg _)
  have hL : Tendsto (fun k=>K^2*(∫ x,‖F k x-f x‖^2 ∂μ)) atTop (𝓝 0) := by
    simpa using hS.const_mul (K^2)
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hB hL


variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)

def ActualPhysicalRootApprox.multiply (F : ActualPhysicalRootApprox d)
    (η : E→ℝ) (Dη : Fin (d+1)→E→ℝ)
    (hη : Continuous η) (hDη : ∀ j,Continuous (Dη j))
    (hJet : ∀ j z t,HasDerivAt (fun s=>η (j.insertNth s z)) (Dη j (j.insertNth t z)) t)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hBK : ∀ x,‖η x‖≤K) (hBL : ∀ j x,‖Dη j x‖≤L) : ActualPhysicalRootApprox d := by
  let P (j : Fin (d+1)) (x : E) := η x*F.df j x
  let Q (j : Fin (d+1)) (x : E) := Dη j x*F.f x
  let A (k : ℕ) (j : Fin (d+1)) (x : E) := η x*F.approxJet k j x
  let B (k : ℕ) (j : Fin (d+1)) (x : E) := Dη j x*F.approx k x
  have hFM (k) : MemLp (F.approx k) 2 :=
    (F.approxContinuous k).memLp_of_hasCompactSupport (F.approxCompact k)
  have hDFM (k j) : MemLp (F.approxJet k j) 2 :=
    (F.approxJetContinuous k j).memLp_of_hasCompactSupport (F.approxJetCompact k j)
  have hp (j) : MemLp (P j) 2 := actual_fixed_real_multiplier_memLp volume η (F.df j) hη.aestronglyMeasurable (F.dfMem j) K hBK
  have hq (j) : MemLp (Q j) 2 := actual_fixed_real_multiplier_memLp volume (Dη j) F.f (hDη j).aestronglyMeasurable F.fMem L (hBL j)
  have hA (k j) : MemLp (A k j) 2 := actual_fixed_real_multiplier_memLp volume η (F.approxJet k j) hη.aestronglyMeasurable (hDFM k j) K hBK
  have hB (k j) : MemLp (B k j) 2 := actual_fixed_real_multiplier_memLp volume (Dη j) (F.approx k) (hDη j).aestronglyMeasurable (hFM k) L (hBL j)
  have hS : Tendsto (fun k=>∫ x,‖F.approx k x-F.f x‖^2) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sq_abs] using F.approxStrong
  have hSd (j) : Tendsto (fun k=>∫ x,‖F.approxJet k j x-F.df j x‖^2) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sq_abs] using F.approxJetStrong j
  refine {
    f := fun x=>η x*F.f x
    df := fun j x=>P j x+Q j x
    approx := fun k x=>η x*F.approx k x
    approxJet := fun k j x=>A k j x+B k j x
    fMeasure := hη.measurable.mul F.fMeasure
    dfMeasure := fun j=>(hη.measurable.mul (F.dfMeasure j)).add ((hDη j).measurable.mul F.fMeasure)
    fMem := actual_fixed_real_multiplier_memLp volume η F.f hη.aestronglyMeasurable F.fMem K hBK
    dfMem := fun j=>(hp j).add (hq j)
    approxContinuous := fun k=>hη.mul (F.approxContinuous k)
    approxJetContinuous := fun k j=>(hη.mul (F.approxJetContinuous k j)).add ((hDη j).mul (F.approxContinuous k))
    approxCompact := fun k=>(F.approxCompact k).mul_left
    approxJetCompact := fun k j=>((F.approxJetCompact k j).mul_left (f:=η)).add ((F.approxCompact k).mul_left (f:=Dη j))
    approxDerivative := ?_
    approxStrong := ?_
    approxJetStrong := ?_ }
  · intro k j z t
    have h := (hJet j z t).mul (F.approxDerivative k j z t)
    convert h using 1
    simp only [A,B,add_comm]
  · simpa only [Real.norm_eq_abs,sq_abs] using actual_fixed_real_multiplier_strong volume η F.approx F.f hη.aestronglyMeasurable hFM F.fMem K hK hBK hS
  · intro j
    have h := actual_L2_addition_from_strong volume (fun k=>A k j) (fun k=>B k j) (P j) (Q j)
      (fun k=>(hA k j).aestronglyMeasurable) (fun k=>(hB k j).aestronglyMeasurable) (hp j).aestronglyMeasurable (hq j).aestronglyMeasurable
      (fun k=>(memLp_two_iff_integrable_sq_norm (hA k j).aestronglyMeasurable).mp (hA k j))
      (fun k=>(memLp_two_iff_integrable_sq_norm (hB k j).aestronglyMeasurable).mp (hB k j))
      ((memLp_two_iff_integrable_sq_norm (hp j).aestronglyMeasurable).mp (hp j))
      ((memLp_two_iff_integrable_sq_norm (hq j).aestronglyMeasurable).mp (hq j))
      (actual_fixed_real_multiplier_strong volume η (fun k=>F.approxJet k j) (F.df j) hη.aestronglyMeasurable (fun k=>hDFM k j) (F.dfMem j) K hK hBK (hSd j))
      (actual_fixed_real_multiplier_strong volume (Dη j) F.approx F.f (hDη j).aestronglyMeasurable hFM F.fMem L hL (hBL j) hS)
    simpa only [Real.norm_eq_abs,sq_abs] using h

#print axioms actual_fixed_real_multiplier_memLp
#print axioms actual_fixed_real_multiplier_strong
#print axioms ActualPhysicalRootApprox.multiply
end LiebFiniteSpinSewing
