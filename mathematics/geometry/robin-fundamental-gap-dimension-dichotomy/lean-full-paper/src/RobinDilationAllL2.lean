import RobinDilationStrong

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 2000000

theorem dilation_op_uniform (K : Region dim) {c : Point dim} (hc : c ∈ K.carrier)
    (n : ℕ) (u : BulkL2 K.carrier) :
    ‖dilationOp K hc (SharpSteklov.steklov_scale_pos n) (SharpSteklov.steklov_scale_lt_one n) u‖ ≤
      (1+2^dim)*‖u‖ := by
  apply (dilation_op_norm_le K hc (SharpSteklov.steklov_scale_pos n)
    (SharpSteklov.steklov_scale_lt_one n) _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hs := SharpSteklov.steklov_scale_pos n
  have hi : (SharpSteklov.steklovScale n)⁻¹ ≤ 2 := by
    exact (inv_le_iff_one_le_mul₀ hs).2 (by linarith [SharpSteklov.steklov_scale_half n])
  have hp : ((SharpSteklov.steklovScale n)^dim)⁻¹ ≤ (2:ℝ)^dim := by
    rw [←inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hi _
  rw [Real.sqrt_le_left (by positivity)]
  have hp2 : (1+(2:ℝ)^dim)^2 ≥ (2:ℝ)^dim := by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) dim]
  exact hp.trans hp2

theorem dilation_allL2_strong (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) (u : BulkL2 K.carrier) :
    Tendsto (fun n => dilationOp K hc (SharpSteklov.steklov_scale_pos n)
      (SharpSteklov.steklov_scale_lt_one n) u) atTop (𝓝 u) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let C : ℝ := 1+2^dim
  have hC : 0<C := by dsimp [C]; positivity
  let δ : ℝ := ε/(4*(C+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨f,hf,hfm⟩ := (Lp.memLp u).exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞)≠⊤) (show ENNReal.ofReal δ ≠ 0 from ENNReal.ofReal_ne_zero_iff.mpr hδ)
  let v := hfm.toLp (f : Point dim → ℝ)
  have hUV : ‖u-v‖ ≤ δ := by
    rw [show u = (Lp.memLp u).toLp u from (Lp.toLp_coeFn u _).symm,←MemLp.toLp_sub,Lp.norm_toLp]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    simpa [ENNReal.toReal_ofReal hδ.le] using h
  have hV := dilation_boundedContinuous_strong K hc f
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hV (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  let T := dilationOp K hc (SharpSteklov.steklov_scale_pos n) (SharpSteklov.steklov_scale_lt_one n)
  have hT : ‖T (u-v)‖ ≤ C*‖u-v‖ := dilation_op_uniform K hc n _
  have hV' : ‖T v-v‖ < ε/2 := by
    have H := hN n hn
    rwa [dist_eq_norm] at H
  change dist (T u) u < ε
  rw [dist_eq_norm]
  have hEq : T u-u = T (u-v)+(T v-v)+(v-u) := by rw [map_sub]; abel
  rw [hEq]
  have H₁ := (norm_add_le (T (u-v)+(T v-v)) (v-u)).trans
    (add_le_add_right (norm_add_le (T (u-v)) (T v-v)) _)
  have H₂ : ‖v-u‖ ≤ δ := by rwa [norm_sub_rev]
  have hCδ : C*δ+δ = ε/4 := by
    dsimp [δ]
    field_simp
    <;> ring
  have HH := mul_le_mul_of_nonneg_left hUV hC.le
  linarith

#print axioms dilation_op_uniform
#print axioms dilation_allL2_strong
end RobinFull
