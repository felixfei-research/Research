import LuRowlettActualUniformPerturbation
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def smoothError (h:ℂ→ℝ) (r:ℝ) (w:ℂ) := h ((r:ℂ)*w)-h 0

def smoothUniformBound (h:ℂ→ℝ) (r:ℝ) := sSup ((fun w=>|smoothError h r w|) '' annulus)

theorem annulusNonempty : annulus.Nonempty := by
  refine ⟨(3/2:ℝ),?_⟩
  change 1<‖((3/2:ℝ):ℂ)‖ ∧ ‖((3/2:ℝ):ℂ)‖<2
  rw [Complex.norm_real,Real.norm_eq_abs]; norm_num

theorem smoothUniformSmall (h:ℂ→ℝ) (hc:ContinuousAt h 0) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ w∈annulus, |smoothError h r.1 w|<ε := by
  obtain ⟨δ,hδ,hh⟩:=Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [positiveRadiusTendsto.eventually_lt_const (show 0<δ/2 by positivity)] with r hr
  intro w hw
  have hn:‖(r.val:ℂ)*w‖≤2*r.val:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.2]
    exact (mul_le_mul_of_nonneg_left hw.2.le r.2.le).trans_eq (by ring)
  have hd:dist ((r.val:ℂ)*w) 0<δ:=by rw [dist_zero_right]; linarith
  simpa [smoothError,Real.dist_eq] using hh hd

theorem smoothBoundTendsto (h:ℂ→ℝ) (hc:ContinuousAt h 0) :
    Tendsto (fun r:{r:ℝ // 0<r}=>smoothUniformBound h r.val) positiveRadiusFilter (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [smoothUniformSmall h hc (ε/2) (by positivity)] with r hr
  let S: Set ℝ := (fun w=>|smoothError h r.val w|) '' annulus
  have hn:S.Nonempty:=annulusNonempty.image _
  have hb:BddAbove S:=⟨ε/2,by rintro x ⟨w,hw,rfl⟩; exact (hr w hw).le⟩
  have hlu : sSup S≤ε/2:=csSup_le hn (by rintro x ⟨w,hw,rfl⟩; exact (hr w hw).le)
  obtain ⟨x,hx⟩:=hn
  have hl:0≤sSup S:=by
    obtain ⟨w,hw,rfl⟩:=hx
    exact (abs_nonneg _).trans (le_csSup hb ⟨w,hw,rfl⟩)
  change dist (sSup S) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hl]
  linarith

theorem smoothUniformBoundEventually (h:ℂ→ℝ) (hc:ContinuousAt h 0) :
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ w∈annulus, |smoothError h r.val w|≤smoothUniformBound h r.val := by
  filter_upwards [smoothUniformSmall h hc 1 one_pos] with r hr
  intro w hw
  apply le_csSup
  · exact ⟨1,by rintro x ⟨z,hz,rfl⟩; exact (hr z hz).le⟩
  · exact ⟨w,hw,rfl⟩

theorem smoothPlusFarMeasurable (h:ℂ→ℝ) (hm:Measurable h) (μ:SignedMeasure ℂ) (r:ℝ) :
    AEStronglyMeasurable (fun w=>smoothError h r w+signedFarPotential μ r w) annulusMeasure := by
  have hs:Measurable (smoothError h r):=(hm.comp (by fun_prop)).sub measurable_const
  have hf:StronglyMeasurable (fun w=>signedFarPotential μ r w):=by
    unfold signedFarPotential
    exact (farKernelJointMeasurable r).stronglyMeasurable.integral_prod_right.sub
      (farKernelJointMeasurable r).stronglyMeasurable.integral_prod_right
  exact hs.aestronglyMeasurable.add hf.aestronglyMeasurable

theorem smoothFarUniformBound (h:ℂ→ℝ) (hc:ContinuousAt h 0) (μ:SignedMeasure ℂ) :
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ᵐ w∂annulusMeasure,
      |smoothError h r.val w+signedFarPotential μ r.val w|≤smoothUniformBound h r.val+farUniformBound μ r.val := by
  filter_upwards [smoothUniformBoundEventually h hc] with r hr
  filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
  exact (abs_add_le _ _).trans (add_le_add (hr w hw) (signedFarUniformBound μ r.val r.property w hw))

#print axioms smoothBoundTendsto
#print axioms smoothFarUniformBound
end
end LuRowlettLogPotential
