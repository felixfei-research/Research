import SemidiskRoofNormal
import SemidiskLebesgueScaledDensity
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

def scaledCurve (γ:ℝ→Point) (t r x:ℝ):Point:=r⁻¹•(γ (t+r*x)-γ t)

theorem scaledCurve_uniform {γ:ℝ→Point} {t:ℝ} {v:Point} (hd:HasDerivAt γ v t)
    {L:ℝ} (hL:0<L) :
    ∀ ε>0,∀ᶠ r:ℝ in 𝓝[>] 0,∀ x∈Icc (-L) L,‖scaledCurve γ t r x-x•v‖≤ε := by
  intro ε hε
  obtain ⟨δ,hδ,hB⟩:=Metric.tendsto_nhdsWithin_nhds.mp hd.tendsto_slope_zero (ε/L) (div_pos hε hL)
  have hR:∀ᶠ r:ℝ in 𝓝[>] 0,r<δ/L:=(nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ)) (Iio_mem_nhds (div_pos hδ hL))
  filter_upwards [self_mem_nhdsWithin,hR] with r hr hrr x hx
  have hr:0<r:=hr
  have hX:|x|≤L:=abs_le.mpr hx
  by_cases hx0:x=0
  · simp [scaledCurve,hx0,hε.le]
  have hsr:|r*x|<δ:=by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hX hr.le).trans_lt ((lt_div_iff₀ hL).mp hrr)
  have hS:=hB (show r*x∈({0}:Set ℝ)ᶜ by simpa using mul_ne_zero hr.ne' hx0)
    (by simpa [Real.dist_eq] using hsr)
  rw [dist_eq_norm] at hS
  have he:scaledCurve γ t r x-x•v=x•((r*x)⁻¹•(γ (t+r*x)-γ t)-v) := by
    rw [scaledCurve,smul_sub x,smul_smul]
    have hE:x*(r*x)⁻¹=r⁻¹:=by field_simp [hr.ne',hx0]
    rw [hE]
  rw [he,norm_smul,Real.norm_eq_abs]
  calc
    _≤L*(ε/L):=mul_le_mul hX hS.le (norm_nonneg _) hL.le
    _=ε:=mul_div_cancel₀ _ hL.ne'

theorem scaledCurve_test_limit {γ:ℝ→Point} {t:ℝ} {v:Point} (hd:HasDerivAt γ v t)
    (hγ:Measurable γ) {w:ℝ→ℝ} (hw:LocallyIntegrable w volume)
    {L:ℝ} (hL:0<L) (hLeb:Tendsto (fun r:ℝ=>∫ x in Icc (-L) L,|w (t+r*x)-w t|)
        (𝓝[>] 0) (𝓝 0))
    {φ:Point→ℝ} {C:NNReal} (hφ:LipschitzWith C φ) (hB:∃ B:ℝ,0≤B ∧ ∀ p,|φ p|≤B) :
    Tendsto (fun r:ℝ=>∫ x in Icc (-L) L,φ (scaledCurve γ t r x)*w (t+r*x)) (𝓝[>] 0)
      (𝓝 (w t*(∫ x in Icc (-L) L,φ (x•v)))) := by
  obtain ⟨B,hB,HB⟩:=hB
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ:=ε/(4*(1+B+|w t| * (C:ℝ)*(2*L)))
  have hδ:0<δ:=by dsimp [δ];positivity
  have hW:=hLeb.eventually (Iio_mem_nhds hδ)
  have hγlim:=scaledCurve_uniform hd hL δ hδ
  filter_upwards [self_mem_nhdsWithin,hW,hγlim] with r hr hW hγlim
  have hr:0<r:=hr
  let I:=Icc (-L) L
  have hwr:IntegrableOn (fun x=>w (t+r*x)) I volume := by
    have hloc:IntervalIntegrable w volume (t+r*(-L)) (t+r*L):=intervalIntegrable_iff.2
      ((hw.integrableOn_isCompact isCompact_uIcc).mono_set Ioc_subset_Icc_self)
    have H:=hloc.comp_add_right (c:=t)
    have H2:IntervalIntegrable (fun x=>w (x+t)) volume (r*(-L)) (r*L):=by
      convert H using 1 <;> ring
    have H3:=H2.comp_mul_left (c:=r)
    have H4:IntervalIntegrable (fun x=>w (t+r*x)) volume (-L) L:=by
      simpa only [mul_div_cancel_left₀ _ hr.ne',add_comm t] using H3
    change Integrable (fun x=>w (t+r*x)) (volume.restrict (Icc (-L) L))
    rw [←restrict_Ioc_eq_restrict_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -L≤L)).1 H4
  have hφr:Measurable (fun x=>φ (scaledCurve γ t r x)):=
    hφ.continuous.measurable.comp (measurable_const.smul ((hγ.comp (measurable_const.add (measurable_const.mul measurable_id))).sub measurable_const))
  have hφv:Measurable (fun x=>φ (x•v)):=hφ.continuous.measurable.comp (show Measurable (fun x:ℝ=>x•v) from measurable_id.smul measurable_const)
  have hI:IntegrableOn (fun x=>φ (scaledCurve γ t r x)*w (t+r*x)) I volume:=
    hwr.bdd_mul hφr.aestronglyMeasurable ⟨B,fun x=>by simpa [Real.norm_eq_abs] using HB _⟩
  have hJ:IntegrableOn (fun x=>w t*φ (x•v)) I volume:=by
    have H:IntegrableOn (fun _ :ℝ=>w t) I volume:=integrableOn_const isCompact_Icc.measure_lt_top.ne
    simpa [mul_comm] using H.bdd_mul hφv.aestronglyMeasurable ⟨B,fun x=>by simpa [Real.norm_eq_abs] using HB _⟩
  rw [Real.dist_eq,←integral_const_mul,←integral_sub hI hJ]
  let Q (x:ℝ):ℝ:=φ (scaledCurve γ t r x)*w (t+r*x)-w t*φ (x•v)
  change |∫ x in I,Q x|<ε
  have hMaj:IntegrableOn (fun x=>B * |w (t+r*x)-w t|+|w t| * (C:ℝ)*δ) I volume:=
    ((hwr.sub (integrableOn_const isCompact_Icc.measure_lt_top.ne)).abs.const_mul B).add
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hEst(x:ℝ) (hx:x∈I):|Q x|≤B * |w (t+r*x)-w t|+|w t| * (C:ℝ)*δ := by
    have hD:=hφ.dist_le_mul (scaledCurve γ t r x) (x•v)
    rw [Real.dist_eq,dist_eq_norm] at hD
    have hD':|φ (scaledCurve γ t r x)-φ (x•v)|≤(C:ℝ)*δ:=
      hD.trans (mul_le_mul_of_nonneg_left (hγlim x hx) C.coe_nonneg)
    unfold Q
    rw [show φ (scaledCurve γ t r x)*w (t+r*x)-w t*φ (x•v)=
       φ (scaledCurve γ t r x)*(w (t+r*x)-w t)+w t*(φ (scaledCurve γ t r x)-φ (x•v)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (HB _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hD' (abs_nonneg _))
  calc
    _≤∫ x in I,|Q x|:=abs_integral_le_integral_abs
    _≤∫ x in I,B * |w (t+r*x)-w t|+|w t| * (C:ℝ)*δ :=
      setIntegral_mono_on (hI.sub hJ).abs hMaj measurableSet_Icc hEst
    _=B*(∫ x in I,|w (t+r*x)-w t|)+|w t| * (C:ℝ)*δ * (2*L):=by
      have hA:IntegrableOn (fun x=>B * |w (t+r*x)-w t|) I volume:=
        ((hwr.sub (integrableOn_const isCompact_Icc.measure_lt_top.ne)).abs.const_mul B)
      have hD:IntegrableOn (fun _ :ℝ=>|w t| * (C:ℝ)*δ) I volume:=integrableOn_const isCompact_Icc.measure_lt_top.ne
      rw [integral_add hA hD,integral_const_mul,setIntegral_const,smul_eq_mul]
      change B*(∫ x in I,|w (t+r*x)-w t|)+(volume (Icc (-L) L)).toReal*(|w t| * (C:ℝ)*δ)=_
      rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
      ring
    _≤B*δ+|w t| * (C:ℝ)*δ * (2*L):=by gcongr
    _<ε:=by
      have H:δ * (4*(1+B+|w t| * (C:ℝ)*(2*L)))=ε:=by dsimp [δ];field_simp
      nlinarith [mul_pos hδ (show 0<1+B+|w t| * (C:ℝ)*(2*L) by positivity)]

#print axioms scaledCurve_uniform
#print axioms scaledCurve_test_limit
end SemidiskPhysical
