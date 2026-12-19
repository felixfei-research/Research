import SemidiskLipschitzFTC
import Mathlib.Topology.MetricSpace.Lipschitz
noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped NNReal Topology

theorem scaled_flat_graph_height
    {γ : ℝ→ℝ} (hγ0 : γ 0=0) (hγ : HasDerivAt γ 0 0) (L : ℝ) :
    ∀ ε>0,∀ᶠ r : ℝ in 𝓝[>] 0,∀ x∈Icc (-L) L, |γ (r*x)/r|≤ε := by
  intro ε hε
  let M := max L 1
  have hM : 0<M := zero_lt_one.trans_le (le_max_right _ _)
  have hS := hγ.tendsto_slope_zero
  simp only [hγ0,zero_add,sub_zero,smul_eq_mul] at hS
  have hE := hS.eventually (Metric.ball_mem_nhds _ (show 0<ε/M by positivity))
  rw [eventually_nhdsWithin_iff] at hE
  obtain ⟨s,hs,hso,hsc⟩ := eventually_nhds_iff.1 hE
  obtain ⟨δ,hδ,hδs⟩ := Metric.mem_nhds_iff.1 (hso.mem_nhds hsc)
  have hR' : ∀ᶠ r : ℝ in 𝓝 0, r<δ/M := Iio_mem_nhds (by positivity)
  have hR : ∀ᶠ r : ℝ in 𝓝[>] 0, r<δ/M := hR'.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hR] with r hr hrl x hx
  have hr : 0<r := hr
  have hxM : |x|≤M := (abs_le.2 hx).trans (le_max_left _ _)
  have hp : |r*x| < δ := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hxM hr.le).trans_lt ((lt_div_iff₀ hM).1 hrl)
  by_cases h0 : x=0
  · simp [h0,hγ0,hε.le]
  have hp0 : r*x≠0 := mul_ne_zero hr.ne' h0
  have hB : r*x ∈ Metric.ball (0:ℝ) δ := by simpa [Metric.mem_ball,Real.dist_eq] using hp
  have hSmall := hs _ (hδs hB) (show r*x∈({0} : Set ℝ)ᶜ by simpa using hp0)
  change (r*x)⁻¹ * γ (r*x) ∈ Metric.ball (0:ℝ) (ε/M) at hSmall
  have hh : |(r*x)⁻¹*γ (r*x)| < ε/M := by simpa [Metric.mem_ball,Real.dist_eq] using hSmall
  calc
    _ = |x| *|(r*x)⁻¹*γ (r*x)| := by rw [← abs_mul]; congr 1; field_simp
    _ ≤ M*(ε/M) := mul_le_mul hxM hh.le (abs_nonneg _) hM.le
    _ = ε := by field_simp

theorem tangent_graph_measure_real_test
    (γ ω : ℝ→ℝ) (ω₀ : ℝ) (L C B : ℝ) (hL : 0<L) (hC : 0≤C) (hB : 0≤B)
    (φ : ℝ×ℝ→ℝ) (hφ : Continuous φ)
    (hVertical : ∀ x u v,|φ (x,u)-φ (x,v)|≤C*|u-v|)
    (hSup : ∀ x y,|φ (x,y)|≤B)
    (hγ0 : γ 0=0) (hγ : HasDerivAt γ 0 0)
    (hγm : Measurable γ) (hω : LocallyIntegrable ω volume)
    (hLebesgue : Tendsto (fun r : ℝ => (∫ x in (-r*L)..(r*L), |ω x-ω₀|)/r)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ=>∫ x in Icc (-L) L,φ (x,γ (r*x)/r)*ω (r*x)) (𝓝[>] 0)
      (𝓝 (ω₀*(∫ x in Icc (-L) L,φ (x,0)))) := by
  let D := Icc (-L) L
  let χ (r : ℝ) := ∫ x in D, |ω (r*x)-ω₀|
  have hχ : Tendsto χ (𝓝[>] 0) (𝓝 0) := by
    apply hLebesgue.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0<r := hr
    unfold χ D
    rw [← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le (by linarith : -L≤L)]
    have h := intervalIntegral.integral_comp_mul_left (f:=fun x=>|ω x-ω₀|)
      (a:=-L) (b:=L) hr.ne'
    simpa only [smul_eq_mul,mul_neg,neg_mul,div_eq_inv_mul] using h.symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(4*(1+B+|ω₀| *C*(2*L)))
  have hδ : 0<δ := by unfold δ; positivity
  have hχsmall := hχ.eventually (Iio_mem_nhds hδ)
  have hγsmall := scaled_flat_graph_height hγ0 hγ L δ hδ
  filter_upwards [self_mem_nhdsWithin,hχsmall,hγsmall] with r hr hrχ hrg
  have hr : 0<r := hr
  have hωr : IntegrableOn (fun x => ω (r*x)) D volume := by
    change Integrable (fun x => ω (r*x)) (volume.restrict (Icc (-L) L))
    rw [← restrict_Ioc_eq_restrict_Icc]
    change IntegrableOn (fun x => ω (r*x)) (Ioc (-L) L) volume
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -L≤L)]
    have hi : IntervalIntegrable ω volume (r*(-L)) (r*L) :=
      intervalIntegrable_iff.2 ((hω.integrableOn_isCompact isCompact_uIcc).mono_set
        (by intro y hy; exact ⟨hy.1.le,hy.2⟩))
    simpa only [mul_div_cancel_left₀ _ hr.ne'] using hi.comp_mul_left (c:=r)
  have hω₀ : IntegrableOn (fun _ : ℝ=>ω₀) D volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hA (r : ℝ) : Measurable (fun x : ℝ=>φ (x,γ (r*x)/r)) :=
    hφ.measurable.comp (measurable_id.prod_mk ((hγm.comp (measurable_const.mul measurable_id)).div_const r))
  have hFlat : Measurable (fun x : ℝ=>φ (x,0)) :=
    hφ.measurable.comp (measurable_id.prod_mk measurable_const)
  have hInt1 : IntegrableOn (fun x=>φ (x,γ (r*x)/r)*ω (r*x)) D volume :=
    hωr.bdd_mul (hA r).aestronglyMeasurable ⟨B,fun x=> by simpa [Real.norm_eq_abs] using hSup x (γ (r*x)/r)⟩
  have hInt2 : IntegrableOn (fun x=>ω₀*φ (x,0)) D volume :=
    by simpa only [mul_comm] using hω₀.bdd_mul hFlat.aestronglyMeasurable ⟨B,fun x=> by simpa [Real.norm_eq_abs] using hSup x 0⟩
  rw [Real.dist_eq,← integral_const_mul,← integral_sub hInt1 hInt2]
  let F (x : ℝ) := φ (x,γ (r*x)/r)*ω (r*x) - ω₀*φ (x,0)
  change |∫ x in D,F x|<ε
  have hi : IntegrableOn F D volume := hInt1.sub hInt2
  have hMaj : IntegrableOn (fun x=>B*|ω (r*x)-ω₀| + |ω₀| *C*δ) D volume :=
    ((hωr.sub hω₀).abs.const_mul B).add
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hbnd x (hx : x∈D) : |F x| ≤ B*|ω (r*x)-ω₀|+|ω₀| *C*δ := by
    have hS := (hVertical x (γ (r*x)/r) 0).trans
      (mul_le_mul_of_nonneg_left (by simpa using hrg x hx) hC)
    unfold F
    rw [show φ (x,γ (r*x)/r)*ω (r*x)-ω₀*φ (x,0) =
       φ (x,γ (r*x)/r)*(ω (r*x)-ω₀)+ω₀*(φ (x,γ (r*x)/r)-φ (x,0)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (hSup _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hS (abs_nonneg _))
  calc
    _ ≤ ∫ x in D,|F x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in D,B*|ω (r*x)-ω₀|+|ω₀| *C*δ :=
      setIntegral_mono_on hi.abs hMaj measurableSet_Icc hbnd
    _ = B*χ r+|ω₀| *C*δ*(2*L) := by
      have h1 : Integrable (fun x=>B*|ω (r*x)-ω₀|) (volume.restrict D) :=
        ((hωr.sub hω₀).abs.const_mul B)
      have h2 : Integrable (fun _ : ℝ => |ω₀| *C*δ) (volume.restrict D) :=
        integrableOn_const isCompact_Icc.measure_lt_top.ne
      rw [integral_add h1 h2,integral_const_mul,setIntegral_const,smul_eq_mul]
      change B*χ r+(volume (Icc (-L) L)).toReal*(|ω₀| *C*δ)=_
      rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
      ring
    _ ≤ B*δ+|ω₀| *C*δ*(2*L) := by gcongr
    _ < ε := by
      have h δ' (hδ' : δ'=δ) : δ'*(4*(1+B+|ω₀| *C*(2*L)))=ε := by
        rw [hδ']; unfold δ; field_simp
      have h1 := h δ rfl
      nlinarith [mul_pos hδ (show 0<1+B+|ω₀| *C*(2*L) by positivity),
        mul_nonneg hδ.le (show 0≤B+|ω₀| *C*(2*L) by positivity)]

#print axioms scaled_flat_graph_height
#print axioms tangent_graph_measure_real_test
end SemidiskModel
