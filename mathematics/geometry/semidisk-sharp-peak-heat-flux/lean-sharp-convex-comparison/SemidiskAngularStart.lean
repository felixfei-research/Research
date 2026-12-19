import SemidiskSharpOverlap
noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology

theorem angular_quotient_limit (U : Point→ℝ) (hU : Continuous U)
    (k g : ℝ) (hk : 0<k)
    (hFlat : ∀ ε>0,∀ᶠ r : ℝ in 𝓝[>] 0,∀ θ∈Ioo (0:ℝ) Real.pi,
      |U (r*Real.cos θ,r*Real.sin θ)/r-g*Real.sin θ|≤ε) :
    Tendsto (fun r => angularMoment U r/j1 (k*r)) (𝓝[>] 0) (𝓝 (Real.pi*g/k)) := by
  let S := Ioo (0:ℝ) Real.pi
  have hA : Tendsto (fun r=>angularMoment U r/r) (𝓝[>] 0) (𝓝 (g*(Real.pi/2))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε/(2*Real.pi)
    have hδ : 0<δ := by unfold δ; positivity
    filter_upwards [hFlat δ hδ] with r hr
    have hInt1 : IntegrableOn (fun θ => (U (r*Real.cos θ,r*Real.sin θ)/r)*Real.sin θ) S :=
      ((by fun_prop : Continuous (fun θ => (U (r*Real.cos θ,r*Real.sin θ)/r)*Real.sin θ)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hInt2 : IntegrableOn (fun θ => g*(Real.sin θ)^2) S :=
      ((by fun_prop : Continuous (fun θ => g*(Real.sin θ)^2)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hR : angularMoment U r/r = ∫ θ in S,(U (r*Real.cos θ,r*Real.sin θ)/r)*Real.sin θ := by
      unfold angularMoment
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all _ fun _=>by ring)
    have h0 : g*(Real.pi/2) = ∫ θ in S,g*(Real.sin θ)^2 := by
      unfold S
      rw [integral_const_mul,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_sin_sq_pi]
    rw [Real.dist_eq,hR,h0,← integral_sub hInt1 hInt2]
    calc
      _ ≤ ∫ θ in S,|(U (r*Real.cos θ,r*Real.sin θ)/r)*Real.sin θ-g*(Real.sin θ)^2| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _ in S,δ := by
        apply setIntegral_mono_on (hInt1.sub hInt2).abs
          (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
        intro θ hθ
        change |U (r*Real.cos θ,r*Real.sin θ)/r*Real.sin θ-g*(Real.sin θ)^2|≤δ
        rw [show U (r*Real.cos θ,r*Real.sin θ)/r*Real.sin θ-g*(Real.sin θ)^2 =
          (U (r*Real.cos θ,r*Real.sin θ)/r-g*Real.sin θ)*Real.sin θ by ring,abs_mul]
        exact (mul_le_mul (hr θ hθ) (Real.abs_sin_le_one _) (abs_nonneg _) hδ.le).trans_eq (mul_one _)
      _ = Real.pi*δ := by
        rw [setIntegral_const,smul_eq_mul]
        change (volume (Ioo (0:ℝ) Real.pi)).toReal*δ=_
        rw [Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal Real.pi_pos.le]
      _ < ε := by
        have hE : Real.pi*δ=ε/2 := by unfold δ; field_simp
        linarith
  have hBder : HasDerivAt (fun r=>j1 (k*r)) (k/2) 0 := by
    have H : HasDerivAt j1 (1/2) (k*(0:ℝ)) := by
      simpa [j1p_zero] using j1_hasDeriv 0
    have H' := H.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_mul k)
    convert H' using 1 <;> ring
  have hB : Tendsto (fun r=>j1 (k*r)/r) (𝓝[>] 0) (𝓝 (k/2)) := by
    simpa only [zero_add,mul_zero,j1_zero,sub_zero,smul_eq_mul,div_eq_inv_mul]
      using hBder.tendsto_slope_zero_right
  have hm := hA.div hB (by positivity : k/2≠0)
  have hE : g*(Real.pi/2)/(k/2)=Real.pi*g/k := by field_simp <;> ring
  rw [hE] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0<r := hr
  change (angularMoment U r/r)/(j1 (k*r)/r) = _
  rw [div_div_div_cancel_right₀ hr.ne']

#print axioms angular_quotient_limit
end SemidiskModel
