import MottStrip
import MottEigenChange
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace MottCoefficient

noncomputable def weightedStrip (μ : Measure (ℝ×ℝ)) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, (window δ).indicator (fun z=>ENNReal.ofReal (Real.pi/(z.1-z.2))) z ∂μ

noncomputable def mottVelocity (n γ : ℝ) : Measure (ℝ×ℝ) :=
  ((volume : Measure ℝ).prod volume).withDensity
    (fun z=>ENNReal.ofReal (n^2/(2*γ^3)*(z.1-z.2)^2))

/-- With the endpoint density and distance prefactors supplied by the stochastic
trace calculation, the connector integral gives the claimed velocity density. -/
theorem physical_velocity_density {n γ x y : ℝ} (hγ : 0<γ) (hxy : y<x) :
    ENNReal.ofReal (n^2/γ^3) *
      (∫⁻ τ in Ioo 0 ((x-y)/2), ENNReal.ofReal (2*τ*(x-y)/radical (x-y) τ)) =
    ENNReal.ofReal (n^2/(2*γ^3)*(x-y)^2) := by
  rw [coarea_connector_density (sub_pos.mpr hxy),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem actual_kubo_strip {n γ δ : ℝ} (hγ : 0<γ) (hδ : 0≤δ) (hδ1 : δ≤1) :
    weightedStrip (mottVelocity n γ) δ =
      ENNReal.ofReal (Real.pi*n^2/(6*γ^3)*(1-δ^3)) := by
  let c := Real.pi*n^2/(2*γ^3)
  have hc : 0≤c := by dsimp [c]; positivity
  have hm : Measurable ((window δ).indicator (fun z : ℝ×ℝ=>ENNReal.ofReal (Real.pi/(z.1-z.2)))) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_fst.sub measurable_snd))).indicator
      (window_meas δ)
  unfold weightedStrip mottVelocity
  have hmD : Measurable (fun z : ℝ×ℝ => ENNReal.ofReal (n^2/(2*γ^3)*(z.1-z.2)^2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_fst.sub measurable_snd).pow_const 2))
  rw [lintegral_withDensity_eq_lintegral_mul _ hmD hm]
  calc
    _ = ENNReal.ofReal c * unweightedStrip δ := by
      unfold unweightedStrip
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro z
      simp only [Pi.mul_apply]
      by_cases hz : z∈window δ
      · have hp : 0<z.1-z.2 := hδ.trans_lt hz.2.2.1
        rw [indicator_of_mem hz,indicator_of_mem hz,←ENNReal.ofReal_mul (by positivity),
          ←ENNReal.ofReal_mul hc]
        congr 1
        dsimp [c]
        field_simp [hp.ne',hγ.ne']
      · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero,mul_zero]
    _ = _ := by
      rw [physical_strip_integral hδ hδ1,←ENNReal.ofReal_mul hc]
      congr 1
      dsimp [c]
      ring

/-- Extracts the normalized conductivity limit from the genuine cut-strip convergence
and dyadic near-diagonal bound in the original argument. The measures are the
rescaled velocity-correlation measures, not rescaled conductivity. -/
theorem coefficient_from_velocity_limit {n γ C : ℝ} (hγ : 0<γ) (hC : 0≤C)
    (rescaled : ℝ → Measure (ℝ×ℝ))
    (hStrip : ∀ δ∈Ioo (0:ℝ) 1, Tendsto (fun ν=>(weightedStrip (rescaled ν) δ).toReal)
      (𝓝[>] 0) (𝓝 ((weightedStrip (mottVelocity n γ) δ).toReal)))
    (hTail : ∀ δ∈Ioo (0:ℝ) 1, ∀ᶠ ν : ℝ in 𝓝[>] 0,
      |(weightedStrip (rescaled ν) 0).toReal-(weightedStrip (rescaled ν) δ).toReal|≤C*δ^3) :
    Tendsto (fun ν=>(weightedStrip (rescaled ν) 0).toReal) (𝓝[>] 0)
      (𝓝 (Real.pi*n^2/(6*γ^3))) := by
  let B := Real.pi*n^2/(6*γ^3)
  have hB : 0≤B := by dsimp [B]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, (C+B)*δ^3<ε/2 := by
    have hcont : ContinuousAt (fun δ : ℝ=>(C+B)*δ^3) 0 := by fun_prop
    have hLim : Tendsto (fun δ : ℝ=>(C+B)*δ^3) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hLim.eventually_lt_const (by positivity)
  have hI : ∀ᶠ δ : ℝ in 𝓝[>] 0,δ∈Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (show ∀ᶠ δ : ℝ in 𝓝[>] 0,δ<1 from (eventually_lt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds)] with δ h₀ h₁
    exact ⟨h₀,h₁⟩
  obtain ⟨δ,hδ,hSmall⟩ := (hI.and hdsmall).exists
  have hStrip' := hStrip δ hδ
  rw [actual_kubo_strip hγ hδ.1.le hδ.2.le] at hStrip'
  have hz : 0≤1-δ^3 := sub_nonneg.mpr (by nlinarith [pow_le_pow_left₀ hδ.1.le hδ.2.le 3])
  rw [ENNReal.toReal_ofReal (mul_nonneg hB hz)] at hStrip'
  have hMid := (Metric.tendsto_nhds.mp hStrip' (ε/2) (by positivity))
  filter_upwards [hMid,hTail δ hδ] with ν hν ht
  rw [Real.dist_eq] at hν ⊢
  let X := (weightedStrip (rescaled ν) 0).toReal
  let Y := (weightedStrip (rescaled ν) δ).toReal
  change |X-B|<ε
  have htri : |X-B| ≤ |X-Y| + |Y-B*(1-δ^3)| + B*δ^3 := by
    have hB' : |B*(1-δ^3)-B| = B*δ^3 := by
      rw [show B*(1-δ^3)-B= -(B*δ^3) by ring,abs_neg,abs_of_nonneg (mul_nonneg hB (pow_nonneg hδ.1.le _))]
    calc
      _ ≤ |X-Y| + |Y-B| := abs_sub_le _ _ _
      _ ≤ |X-Y| + (|Y-B*(1-δ^3)|+|B*(1-δ^3)-B|) :=
        add_le_add_left (abs_sub_le _ _ _) _
      _ = _ := by rw [hB']; ring
  change |X-Y|≤C*δ^3 at ht
  change |Y-B*(1-δ^3)|<ε/2 at hν
  nlinarith [htri,ht,hν,hSmall]

end MottCoefficient
