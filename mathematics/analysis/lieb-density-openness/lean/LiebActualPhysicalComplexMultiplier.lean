import LiebActualComplexC1PhysicalWeakGraph

/-! Actual fixed bounded continuous C1 multipliers preserve the
physical compact-C1 approximation weak graph. Derivatives are the
literal product terms and all value/jet limits strongly L². The
Harriman phase and its bounded CDF rate fit this construction. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing

theorem actual_fixed_complex_multiplier_memLp
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (M f : X→ℂ)
    (hM : AEStronglyMeasurable M μ) (hf : MemLp f 2 μ)
    (K : ℝ) (hK : ∀ x,‖M x‖≤K) : MemLp (fun x=>M x*f x) 2 μ := by
  apply hf.of_le_mul (hM.mul hf.aestronglyMeasurable) (c:=K)
  filter_upwards [] with x
  change ‖M x*f x‖≤K*‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

theorem actual_fixed_complex_multiplier_strong
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (M : X→ℂ)
    (F : ℕ→X→ℂ) (f : X→ℂ) (hM : AEStronglyMeasurable M μ)
    (hF : ∀ k,MemLp (F k) 2 μ) (hf : MemLp f 2 μ)
    (K : ℝ) (hK : 0≤K) (hBound : ∀ x,‖M x‖≤K)
    (hS : Tendsto (fun k=>∫ x,‖F k x-f x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k=>∫ x,‖M x*F k x-M x*f x‖^2 ∂μ) atTop (𝓝 0) := by
  have hI (k) := (memLp_two_iff_integrable_sq_norm ((hF k).sub hf).aestronglyMeasurable).mp ((hF k).sub hf)
  have hP (k) := actual_fixed_complex_multiplier_memLp μ M (F k) hM (hF k) K hBound
  have hp := actual_fixed_complex_multiplier_memLp μ M f hM hf K hBound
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

variable {n : ℕ}
local notation "E" => (Fin (n+1)→ℝ)

def actualComplexMultiplierJet (M : E→ℂ) (DM : Fin (n+1)→E→ℂ) (f : E→ℂ) (df : Fin (n+1)→E→ℂ) (j : Fin (n+1)) (x : E) :=
  M x*df j x+DM j x*f x

theorem actual_physical_complex_C1_multiplier
    (M : E→ℂ) (DM : Fin (n+1)→E→ℂ)
    (hM : Continuous M) (hDM : ∀ j,Continuous (DM j))
    (hJet : ∀ j z t,HasDerivAt (fun s=>M (j.insertNth s z)) (DM j (j.insertNth t z)) t)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hBM : ∀ x,‖M x‖≤K) (hBD : ∀ j x,‖DM j x‖≤L)
    (F : ℕ→E→ℂ) (DF : ℕ→Fin (n+1)→E→ℂ) (f : E→ℂ) (df : Fin (n+1)→E→ℂ)
    (hF : ∀ k,Continuous (F k)) (hDF : ∀ k j,Continuous (DF k j))
    (hKF : ∀ k,HasCompactSupport (F k)) (hKDF : ∀ k j,HasCompactSupport (DF k j))
    (hDer : ∀ k j z t,HasDerivAt (fun s=>F k (j.insertNth s z)) (DF k j (j.insertNth t z)) t)
    (hf : MemLp f 2) (hdf : ∀ j,MemLp (df j) 2)
    (hS : Tendsto (fun k=>∫ x,‖F k x-f x‖^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun k=>∫ x,‖DF k j x-df j x‖^2) atTop (𝓝 0)) :
    let u (x : E) := M x*f x
    let du := actualComplexMultiplierJet M DM f df
    MemLp u 2 ∧ (∀ j,MemLp (du j) 2) ∧ ActualComplexWeakGraph u du ∧
      Tendsto (fun k=>∫ x,‖M x*F k x-u x‖^2) atTop (𝓝 0) ∧
      (∀ j,Tendsto (fun k=>∫ x,‖actualComplexMultiplierJet M DM (F k) (DF k) j x-du j x‖^2) atTop (𝓝 0)) := by
  let A (k : ℕ) (x : E) := M x*F k x
  let B (k : ℕ) := actualComplexMultiplierJet M DM (F k) (DF k)
  let u (x : E) := M x*f x
  let b := actualComplexMultiplierJet M DM f df
  have hFM (k) : MemLp (F k) 2 := (hF k).memLp_of_hasCompactSupport (hKF k)
  have hDFM (k j) : MemLp (DF k j) 2 := (hDF k j).memLp_of_hasCompactSupport (hKDF k j)
  have hA (k) : MemLp (A k) 2 := actual_fixed_complex_multiplier_memLp volume M (F k) hM.aestronglyMeasurable (hFM k) K hBM
  have hu : MemLp u 2 := actual_fixed_complex_multiplier_memLp volume M f hM.aestronglyMeasurable hf K hBM
  have hP (k j) : MemLp (fun x=>M x*DF k j x) 2 :=
    actual_fixed_complex_multiplier_memLp volume M (DF k j) hM.aestronglyMeasurable (hDFM k j) K hBM
  have hp (j) : MemLp (fun x=>M x*df j x) 2 :=
    actual_fixed_complex_multiplier_memLp volume M (df j) hM.aestronglyMeasurable (hdf j) K hBM
  have hQ (k j) : MemLp (fun x=>DM j x*F k x) 2 :=
    actual_fixed_complex_multiplier_memLp volume (DM j) (F k) (hDM j).aestronglyMeasurable (hFM k) L (hBD j)
  have hq (j) : MemLp (fun x=>DM j x*f x) 2 :=
    actual_fixed_complex_multiplier_memLp volume (DM j) f (hDM j).aestronglyMeasurable hf L (hBD j)
  have hB (k j) : MemLp (B k j) 2 := (hP k j).add (hQ k j)
  have hb (j) : MemLp (b j) 2 := (hp j).add (hq j)
  have hAS := actual_fixed_complex_multiplier_strong volume M F f hM.aestronglyMeasurable hFM hf K hK hBM hS
  have hBS (j) : Tendsto (fun k=>∫ x,‖B k j x-b j x‖^2) atTop (𝓝 0) := by
    exact actual_L2_addition_from_strong volume (fun k x=>M x*DF k j x) (fun k x=>DM j x*F k x)
      (fun x=>M x*df j x) (fun x=>DM j x*f x)
      (fun k=>(hP k j).aestronglyMeasurable) (fun k=>(hQ k j).aestronglyMeasurable) (hp j).aestronglyMeasurable (hq j).aestronglyMeasurable
      (fun k=>(memLp_two_iff_integrable_sq_norm (hP k j).aestronglyMeasurable).mp (hP k j))
      (fun k=>(memLp_two_iff_integrable_sq_norm (hQ k j).aestronglyMeasurable).mp (hQ k j))
      ((memLp_two_iff_integrable_sq_norm (hp j).aestronglyMeasurable).mp (hp j))
      ((memLp_two_iff_integrable_sq_norm (hq j).aestronglyMeasurable).mp (hq j))
      (actual_fixed_complex_multiplier_strong volume M (fun k=>DF k j) (df j) hM.aestronglyMeasurable (fun k=>hDFM k j) (hdf j) K hK hBM (hSd j))
      (actual_fixed_complex_multiplier_strong volume (DM j) F f (hDM j).aestronglyMeasurable hFM hf L hL (hBD j) hS)
  have hWeak (k) : ActualComplexWeakGraph (A k) (B k) := by
    apply actual_compact_C1_complex_weak_graph
    · exact hM.mul (hF k)
    · intro j
      exact (hM.mul (hDF k j)).add ((hDM j).mul (hF k))
    · exact (hKF k).mul_left
    · intro j
      exact ((hKDF k j).mul_left (f:=M)).add ((hKF k).mul_left (f:=DM j))
    · intro j z t
      have h := (hJet j z t).mul (hDer k j z t)
      convert h using 1
      simp [B,actualComplexMultiplierJet,add_comm]
  exact ⟨hu,hb,actual_complex_weak_graph_strong_limit A B u b hA hB hu hb hAS hBS hWeak,hAS,hBS⟩

#print axioms actual_fixed_complex_multiplier_memLp
#print axioms actual_fixed_complex_multiplier_strong
#print axioms actual_physical_complex_C1_multiplier
end LiebFiniteSpinSewing

