import ZwartEmptyCollapse
import Mathlib.Topology.MetricSpace.Lipschitz
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ZwartEmpty
variable {Ω Mark : Type*} [MeasurableSpace Ω] [Inhabited Mark] [MeasurableSpace Mark]

theorem positive_reflection_scaling {c t : ℝ} (hc : 0<c) (ht : 0≤t)
    (Y : ℝ→ℝ) (hB : BddBelow (Y '' Icc 0 t)) :
    reflectedWork (fun s=>c*Y s) t=c*reflectedWork Y t := by
  let S := Y '' Icc 0 t
  let U := (fun s=>c*Y s) '' Icc 0 t
  have hSN : S.Nonempty := ⟨Y 0,0,⟨le_rfl,ht⟩,rfl⟩
  have hUN : U.Nonempty := ⟨c*Y 0,0,⟨le_rfl,ht⟩,rfl⟩
  have hUB : BddBelow U := ⟨c*sInf S,by
    rintro y ⟨s,hs,rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hB ⟨s,hs,rfl⟩) hc.le⟩
  have hS : sInf U=c*sInf S := by
    refine le_antisymm ?_ ?_
    · have HH : sInf U/c≤sInf S := le_csInf hSN (by
        rintro y ⟨s,hs,rfl⟩
        exact (div_le_iff₀ hc).2 (by simpa [mul_comm] using (csInf_le hUB ⟨s,hs,rfl⟩)))
      linarith only [(div_le_iff₀ hc).1 HH]
    · apply le_csInf hUN
      rintro y ⟨s,hs,rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hB ⟨s,hs,rfl⟩) hc.le
  unfold reflectedWork
  change c*Y t-min 0 (sInf U)=c*(Y t-min 0 (sInf S))
  rw [hS]
  by_cases hS0 : sInf S≤0
  · rw [min_eq_right hS0,min_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le hS0)]
    ring
  · have hSpos : 0≤sInf S := le_of_not_ge hS0
    rw [min_eq_left (mul_nonneg hc.le hSpos),min_eq_left hSpos]
    ring

theorem actual_RBM_scale_constants {m moment2 : ℝ} (hm : 0<m) (h2 : 0<moment2)
    (β : ℝ) :
    let e := moment2/(2*m)
    (moment2/m)/e^2=2/e ∧
      ∀ (B : ℝ→ℝ) (t : ℝ),0≤t→
        BddBelow ((fun s=>(-β)*s+Real.sqrt (moment2/m)*B s) '' Icc 0 t) →
        reflectedWork (fun s=>(-β/e)*s+Real.sqrt (2/e)*B s) t =
          (reflectedWork (fun s=>(-β)*s+Real.sqrt (moment2/m)*B s) t)/e := by
  dsimp only
  let e := moment2/(2*m)
  have he : 0<e := by dsimp [e]; positivity
  have hVar : (moment2/m)/e^2=2/e := by dsimp [e]; field_simp <;> ring
  refine ⟨hVar,?_⟩
  intro B t ht hB
  have hsd : Real.sqrt (2/e) = Real.sqrt (moment2/m)/e := by
    rw [←hVar,Real.sqrt_div (by positivity),Real.sqrt_sq he.le]
  rw [hsd]
  change reflectedWork (fun s=>(-β/e)*s+Real.sqrt (moment2/m)/e * B s) t =
    reflectedWork (fun s=>(-β)*s+Real.sqrt (moment2/m)*B s) t/e
  rw [show (fun s=>(-β/e)*s+Real.sqrt (moment2/m)/e*B s) =
    (fun s=>e⁻¹*((-β)*s+Real.sqrt (moment2/m)*B s)) by funext s; ring]
  rw [positive_reflection_scaling (inv_pos.mpr he) ht
    (fun s=>(-β)*s+Real.sqrt (moment2/m)*B s) hB]
  ring

section Tests
variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

theorem perturbation_bound_on_uniform_event
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q w : Ω→D) (hq : Measurable q) (hw : Measurable w)
    (f : D→ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) {M δ : ℝ} (hM : 0≤M) (hδ : 0≤δ)
    (hBound : ∀ a,|f a|≤M) {E : Set Ω} (hE : MeasurableSet E)
    (hNear : ∀ ω∉E,dist (q ω) (w ω)≤δ) :
    |(∫ ω,f (q ω) ∂μ)-(∫ ω,f (w ω) ∂μ)|≤(L:ℝ)*δ+2*M*μ.real E := by
  have hqi : Integrable (fun ω=>f (q ω)) μ := (integrable_const M).mono'
    (hf.continuous.measurable.comp hq).aestronglyMeasurable (.of_forall fun ω=>by simpa [Real.norm_eq_abs] using hBound (q ω))
  have hwi : Integrable (fun ω=>f (w ω)) μ := (integrable_const M).mono'
    (hf.continuous.measurable.comp hw).aestronglyMeasurable (.of_forall fun ω=>by simpa [Real.norm_eq_abs] using hBound (w ω))
  have hi : Integrable (E.indicator fun _=>2*M) μ := (integrable_const _).indicator hE
  have hc : Integrable (fun _ : Ω=>(L:ℝ)*δ) μ := integrable_const _
  have ha (ω : Ω) : |f (q ω)-f (w ω)|≤(L:ℝ)*δ+E.indicator (fun _=>2*M) ω := by
    by_cases hwE : ω∈E
    · rw [indicator_of_mem hwE]
      have h := (abs_sub _ _).trans (add_le_add (hBound (q ω)) (hBound (w ω)))
      have H₁ : 0≤(L:ℝ)*δ := by positivity
      linarith
    · rw [indicator_of_notMem hwE,add_zero]
      rw [←Real.dist_eq]
      exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hNear ω hwE) (by positivity))
  have hh := integral_mono (hqi.sub hwi).abs (hc.add hi) ha
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  rw [integral_add hc hi,integral_const,measureReal_univ_eq_one,one_smul,integral_indicator hE,
    setIntegral_const,smul_eq_mul] at hh
  refine (show |(∫ ω,f (q ω) ∂μ)-(∫ ω,f (w ω) ∂μ)|≤∫ ω,|f (q ω)-f (w ω)| ∂μ by
    rw [←integral_sub hqi hwi]
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using
      norm_integral_le_integral_norm (μ:=μ) (fun ω=>f (q ω)-f (w ω))).trans (by linarith)

theorem bounded_Lipschitz_join
    (laws : ℕ→Measure Ω) (hProb : ∀ᶠ n in atTop,IsProbabilityMeasure (laws n))
    (q w : ℕ→Ω→D) (hq : ∀ n,Measurable (q n)) (hw : ∀ n,Measurable (w n))
    (f : D→ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) {M : ℝ} (hM : 0≤M) (hBound : ∀ a,|f a|≤M)
    (hClose : ∀ δ>0,∃ E : ℕ→Set Ω, (∀ n,MeasurableSet (E n)) ∧
      Tendsto (fun n=>laws n (E n)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,∀ ω∉E n,dist (q n ω) (w n ω)≤δ))
    {limit : ℝ} (hWork : Tendsto (fun n=>∫ ω,f (w n ω) ∂laws n) atTop (𝓝 limit)) :
    Tendsto (fun n=>∫ ω,f (q n ω) ∂laws n) atTop (𝓝 limit) := by
  have he : Tendsto (fun n=>(∫ ω,f (q n ω) ∂laws n)-(∫ ω,f (w n ω) ∂laws n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε/(4*((L:ℝ)+1))
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hSmall : (L:ℝ)*δ < ε/2 := by
      dsimp [δ]
      rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg (NNReal.coe_nonneg L) hε.le]
    obtain ⟨E,hE,hMass,hNear⟩ := hClose δ hδ
    have hReal : Tendsto (fun n=>(laws n).real (E n)) atTop (𝓝 0) := by
      simpa only [Measure.real,ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hMass
    have hMul : Tendsto (fun n=>2*M*(laws n).real (E n)) atTop (𝓝 0) := by simpa using hReal.const_mul (2*M)
    filter_upwards [hProb,hNear,hMul.eventually_lt_const (half_pos hε)] with n hP hNear hMassN
    letI := hP
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (perturbation_bound_on_uniform_event (laws n) (q n) (w n) (hq n) (hw n)
      f hf hM hδ.le hBound (hE n) hNear).trans_lt (by linarith)
  simpa only [sub_add_cancel,zero_add] using he.add hWork

end Tests
end ZwartEmpty
