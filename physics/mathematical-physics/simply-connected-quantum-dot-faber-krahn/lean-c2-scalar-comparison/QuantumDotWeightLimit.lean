import QuantumDotWeighted
open Filter Topology Set MeasureTheory
namespace QuantumDotC2

variable {U X B ι : Type*} [MeasurableSpace X] [MeasurableSpace B]
variable (C : DiskCoordinates U X B)

def multiplicativeClose (w' w : PositiveWeights C) (ε : ℝ) : Prop :=
  (∀ᵐ x ∂C.volume, (1-ε)*w.volumeFactor x ≤ w'.volumeFactor x ∧
    w'.volumeFactor x ≤ (1+ε)*w.volumeFactor x) ∧
  (∀ᵐ x ∂C.boundary, (1-ε)*w.boundaryFactor x ≤ w'.boundaryFactor x ∧
    w'.boundaryFactor x ≤ (1+ε)*w.boundaryFactor x)

theorem weighted_forms_close (w' w : PositiveWeights C) {ε a : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1) (ha : 0 ≤ a)
    (h : multiplicativeClose C w' w ε) (u : U) :
    ((1-ε)*qform C w a u ≤ qform C w' a u ∧
      qform C w' a u ≤ (1+ε)*qform C w a u) ∧
    ((1-ε)^2*mass C w u ≤ mass C w' u ∧ mass C w' u ≤ (1+ε)^2*mass C w u) := by
  have hB := boundary_integrable C w u
  have hB' := boundary_integrable C w' u
  have hb₁ : (1-ε)*(∫ x,w.boundaryFactor x*C.traceDensity u x ∂C.boundary) ≤
      ∫ x,w'.boundaryFactor x*C.traceDensity u x ∂C.boundary := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hB.const_mul _) hB' ?_
    filter_upwards [h.2,C.trace_nonneg u] with x hx hu
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hx.1 hu
  have hb₂ : (∫ x,w'.boundaryFactor x*C.traceDensity u x ∂C.boundary) ≤
      (1+ε)*(∫ x,w.boundaryFactor x*C.traceDensity u x ∂C.boundary) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hB' (hB.const_mul _) ?_
    filter_upwards [h.2,C.trace_nonneg u] with x hx hu
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hx.2 hu
  constructor
  · unfold qform
    have hd := integral_nonneg_of_ae (C.dbar_nonneg u)
    constructor <;> nlinarith only
      [mul_le_mul_of_nonneg_left hb₁ ha,mul_le_mul_of_nonneg_left hb₂ ha,
       mul_nonneg hd hε]
  · have hM := mass_integrable C w u
    have hM' := mass_integrable C w' u
    unfold mass
    constructor
    · rw [← integral_const_mul]
      refine integral_mono_ae (hM.const_mul _) hM' ?_
      filter_upwards [h.1,w.bounds_v,C.bulk_nonneg u] with x hx hw hu
      have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-ε)
        (w.lower_pos.le.trans hw.1)) hx.1 2
      rw [mul_pow] at hsq
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsq hu
    · rw [← integral_const_mul]
      refine integral_mono_ae hM' (hM.const_mul _) ?_
      filter_upwards [h.1,w'.bounds_v,C.bulk_nonneg u] with x hx hw hu
      have hsq := pow_le_pow_left₀ (w'.lower_pos.le.trans hw.1) hx.2 2
      rw [mul_pow] at hsq
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsq hu

theorem weighted_bottom_close [Nonempty U] (w' w : PositiveWeights C) {ε a : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1) (ha : 0 ≤ a)
    (h : multiplicativeClose C w' w ε) :
    ((1-ε)/(1+ε)^2)*bottom C w a ≤ bottom C w' a ∧
      bottom C w' a ≤ ((1+ε)/(1-ε)^2)*bottom C w a := by
  apply bottom_comparison C w' w ha (div_nonneg (by linarith) (sq_nonneg _))
    (div_nonneg (by linarith) (sq_nonneg _))
  intro u
  obtain ⟨⟨hq,hq'⟩,⟨hm,hm'⟩⟩ := weighted_forms_close C w' w hε hε₁ ha h u
  have hM := mass_positive C w u
  have hM' := mass_positive C w' u
  have hqn := qform_nonneg C w ha u
  have h₁ : 0 < 1-ε := by linarith
  have h₂ : 0 < 1+ε := by linarith
  unfold quotient
  constructor
  · have hA := div_le_div_of_nonneg_left (mul_nonneg h₁.le hqn) hM' hm'
    have hB := div_le_div_of_nonneg_right hq hM'.le
    convert hA.trans hB using 1
    field_simp [h₂.ne',hM.ne']
  · have hA := div_le_div_of_nonneg_right hq' hM'.le
    have hB := div_le_div_of_nonneg_left (mul_nonneg h₂.le hqn)
      (mul_pos (sq_pos_of_pos h₁) hM) hm
    convert hA.trans hB using 1
    field_simp [h₁.ne',hM.ne']

theorem weighted_bottom_tendsto [Nonempty U] (w : PositiveWeights C) (w' : ι → PositiveWeights C)
    (l : Filter ι) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ ε > 0, ∀ᶠ i in l, multiplicativeClose C (w' i) w ε) :
    Tendsto (fun i => bottom C (w' i) a) l (𝓝 (bottom C w a)) := by
  let q := bottom C w a
  have hA : Tendsto (fun ε : ℝ => (1-ε)/(1+ε)^2*q) (𝓝 0) (𝓝 q) := by
    have hA : ContinuousAt (fun ε : ℝ => (1-ε)/(1+ε)^2*q) 0 := by
      apply ContinuousAt.mul
      · apply ContinuousAt.div (by fun_prop) (by fun_prop)
        norm_num
      · exact continuousAt_const
    simpa [ContinuousAt] using hA
  have hB : Tendsto (fun ε : ℝ => (1+ε)/(1-ε)^2*q) (𝓝 0) (𝓝 q) := by
    have hB : ContinuousAt (fun ε : ℝ => (1+ε)/(1-ε)^2*q) 0 := by
      apply ContinuousAt.mul
      · apply ContinuousAt.div (by fun_prop) (by fun_prop)
        norm_num
      · exact continuousAt_const
    simpa [ContinuousAt] using hB
  apply tendsto_order.2
  constructor
  · intro q' hq'
    have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), q' < (1-ε)/(1+ε)^2*q ∧ 0 < ε ∧ ε < 1 := by
      apply Eventually.and
      · exact (nhdsWithin_le_nhds) ((tendsto_order.1 hA).1 q' hq')
      · exact Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num)))
    obtain ⟨ε,hε,hpos,hsmall⟩ := he.exists
    exact (h ε hpos).mono fun i hi =>
      hε.trans_le (weighted_bottom_close C (w' i) w hpos.le hsmall ha hi).1
  · intro q' hq'
    have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), (1+ε)/(1-ε)^2*q < q' ∧ 0 < ε ∧ ε < 1 := by
      apply Eventually.and
      · exact (nhdsWithin_le_nhds) ((tendsto_order.1 hB).2 q' hq')
      · exact Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num)))
    obtain ⟨ε,hε,hpos,hsmall⟩ := he.exists
    exact (h ε hpos).mono fun i hi =>
      (weighted_bottom_close C (w' i) w hpos.le hsmall ha hi).2.trans_lt hε

end QuantumDotC2
