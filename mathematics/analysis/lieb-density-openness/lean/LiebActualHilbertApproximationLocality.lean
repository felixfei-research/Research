import LiebActualACLocality

/-! Derive the Hilbert-valued one-dimensional Sobolev zero-set locality
from the actual scalar result, by countably many continuous linear
coordinates in a separable Hilbert space. The derivative vanishes on
the zero set of the limiting Hilbert-valued representative, not merely
on each approximating function's zero set. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_Hilbert_coordinate_memLp
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (v : H) (f : X→H) (hf : MemLp f 2 μ) :
    MemLp (fun x=>inner ℝ v (f x)) 2 μ := by
  apply hf.of_le_mul (aestronglyMeasurable_const.inner hf.aestronglyMeasurable) (c:=‖v‖)
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm v (f x)

theorem actual_Hilbert_coordinate_strong_L2
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (v : H) (f : ℕ→X→H) (f0 : X→H)
    (hf : ∀ n,MemLp (f n) 2 μ) (hf0 : MemLp f0 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖f n x-f0 x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(inner ℝ v (f n x)-inner ℝ v (f0 x))^2 ∂μ) atTop (𝓝 0) := by
  have hD (n) : Integrable (fun x=>‖f n x-f0 x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm ((hf n).sub hf0).aestronglyMeasurable).mp ((hf n).sub hf0)
  have hE (n) : Integrable (fun x=>(inner ℝ v (f n x)-inner ℝ v (f0 x))^2) μ := by
    have h := (actual_Hilbert_coordinate_memLp μ v (f n) (hf n)).sub
      (actual_Hilbert_coordinate_memLp μ v f0 hf0)
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have hBd (n x) : (inner ℝ v (f n x)-inner ℝ v (f0 x))^2≤‖v‖^2*‖f n x-f0 x‖^2 := by
    rw [←inner_sub_right]
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (abs_real_inner_le_norm v (f n x-f0 x))
    simpa only [sq_abs,mul_pow] using h
  have hI (n) := integral_mono (hE n) ((hD n).const_mul (‖v‖^2)) (hBd n)
  have hInt (n) : (∫ x,(inner ℝ v (f n x)-inner ℝ v (f0 x))^2 ∂μ)≤‖v‖^2*(∫ x,‖f n x-f0 x‖^2 ∂μ) := by
    simpa only [integral_const_mul] using hI n
  have hT : Tendsto (fun n=>‖v‖^2*(∫ x,‖f n x-f0 x‖^2 ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=‖v‖^2)).mul hS
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hInt hT

theorem actual_dense_Hilbert_coordinates_total
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ→H) (hv : DenseRange v) (w : H) (hw : ∀ n,inner ℝ (v n) w=0) : w=0 := by
  let S := {x : H|inner ℝ x w=0}
  have hC : IsClosed S := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hSub : Set.range v⊆S := by
    rintro _ ⟨n,rfl⟩
    exact hw n
  have hCl := closure_minimal hSub hC
  have hw' : w∈closure (Set.range v) := hv w
  have he : inner ℝ w w=0 := hCl hw'
  exact inner_self_eq_zero.mp he

theorem actual_Hilbert_Sobolev_approximation_locality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    (U W : ℕ→ℝ→H) (u w : ℝ→H)
    (hU : ∀ n,MemLp (U n) 2) (hu : MemLp u 2)
    (hW : ∀ n,MemLp (W n) 2) (hw : MemLp w 2)
    (hD : ∀ n t,HasDerivAt (U n) (W n t) t)
    (hS : Tendsto (fun n=>∫ t,‖U n t-u t‖^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,‖W n t-w t‖^2) atTop (𝓝 0)) :
    ∀ᵐ t ∂volume,u t=0→w t=0 := by
  let v := TopologicalSpace.denseSeq H
  have hv : DenseRange v := TopologicalSpace.denseRange_denseSeq H
  have hScalar (j : ℕ) : ∀ᵐ t ∂volume,inner ℝ (v j) (u t)=0→inner ℝ (v j) (w t)=0 := by
    let a (n : ℕ) (t : ℝ) := inner ℝ (v j) (U n t)
    let da (n : ℕ) (t : ℝ) := inner ℝ (v j) (W n t)
    let a0 (t : ℝ) := inner ℝ (v j) (u t)
    let da0 (t : ℝ) := inner ℝ (v j) (w t)
    have hDer (n t) : HasDerivAt (a n) (da n t) t := by
      have h := (innerSL ℝ (v j)).hasFDerivAt.comp_hasDerivAt t (hD n t)
      exact h
    exact actual_scalar_Sobolev_approximation_locality a da a0 da0
      (fun n=>actual_Hilbert_coordinate_memLp volume (v j) (U n) (hU n))
      (actual_Hilbert_coordinate_memLp volume (v j) u hu)
      (fun n=>actual_Hilbert_coordinate_memLp volume (v j) (W n) (hW n))
      (actual_Hilbert_coordinate_memLp volume (v j) w hw) hDer
      (actual_Hilbert_coordinate_strong_L2 volume (v j) U u hU hu hS)
      (actual_Hilbert_coordinate_strong_L2 volume (v j) W w hW hw hSd) 0
  have hAll := ae_all_iff.mpr hScalar
  filter_upwards [hAll] with t ht hzero
  apply actual_dense_Hilbert_coordinates_total v hv (w t)
  intro j
  exact ht j (by simp [hzero])

#print axioms actual_Hilbert_coordinate_memLp
#print axioms actual_Hilbert_coordinate_strong_L2
#print axioms actual_dense_Hilbert_coordinates_total
#print axioms actual_Hilbert_Sobolev_approximation_locality
end
end LiebFiniteSpinSewing
