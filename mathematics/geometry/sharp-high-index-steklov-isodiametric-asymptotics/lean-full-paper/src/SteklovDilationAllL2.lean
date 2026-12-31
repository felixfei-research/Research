import SteklovDilationStrong

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace SharpSteklov
set_option maxHeartbeats 2000000

theorem steklov_dilation_allL2_strong (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (u : SteklovBulkL2 K) :
    Tendsto (fun n=>steklovDilationOp K hc (steklov_scale_pos n) (steklov_scale_lt_one n) u) atTop (𝓝 u) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨f,hf,hfm⟩ := (Lp.memLp u).exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞)≠⊤) (show ENNReal.ofReal (ε/8)≠0 from ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  let v := hfm.toLp (f:Plane→ℝ)
  have hUV : ‖u-v‖≤ε/8 := by
    rw [show u = (Lp.memLp u).toLp u from (Lp.toLp_coeFn u _).symm,←MemLp.toLp_sub,Lp.norm_toLp]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    simpa [ENNReal.toReal_ofReal (by positivity : 0≤ε/8)] using h
  have hV := steklov_dilation_boundedContinuous_strong K hc f
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hV (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  let T:=steklovDilationOp K hc (steklov_scale_pos n) (steklov_scale_lt_one n)
  have hT : ‖T (u-v)‖≤2*‖u-v‖ := by
    apply (steklov_dilation_op_norm_le K hc (steklov_scale_pos n) (steklov_scale_lt_one n) _).trans
    gcongr
    exact (inv_le_iff_one_le_mul₀ (steklov_scale_pos n)).2 (by linarith [steklov_scale_half n])
  have hV' : ‖T v-v‖<ε/2 := by
    have H:=hN n hn
    rwa [dist_eq_norm] at H
  change dist (T u) u<ε
  rw [dist_eq_norm]
  have hEq : T u-u = T (u-v)+(T v-v)+(v-u) := by rw [map_sub]; abel
  rw [hEq]
  have H₁ := (norm_add_le (T (u-v)+(T v-v)) (v-u)).trans
    (add_le_add_right (norm_add_le (T (u-v)) (T v-v)) _)
  have H₂ : ‖v-u‖≤ε/8 := by rwa [norm_sub_rev]
  linarith

#print axioms steklov_dilation_allL2_strong
end SharpSteklov
