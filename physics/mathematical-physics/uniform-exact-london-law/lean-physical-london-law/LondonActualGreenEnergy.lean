import LondonActualGreenCrossLimit

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Classical weak Newton identity with physical normalization c=4π
for canonical Euclidean volume; not assumed for arbitrary Haar normalization.
It is tested against actual compact C¹ scalar functions and their
actual continuously varying gradient. -/
def LondonWeakNewton (ρ:E→ℝ)(F:E→E)(c:ℝ):Prop:=
  ∀ (U:E→ℝ)(V:E→E),Continuous U→Continuous V→
    (∀x,HasFDerivAt U (innerSL ℝ (V x)) x)→
    (∃r:ℝ,0<r ∧ ∀x,r≤‖x‖→U x=0)→
    (∫x,inner ℝ (F x) (V x) ∂μ)=c*(∫x,ρ x*U x ∂μ)

/-- Actual compact cutoff energy tends to the complete physical
field norm. It uses the derived global L² field, not a supplied
untruncated Green formula. -/
theorem actual_london_green_cut_energy_limit
    (χ:E→ℝ)(F:E→E)(hχ:Continuous χ)(hF:Continuous F)
    (h0:∀x,0≤χ x)(h1:∀x,χ x≤1)(hInner:∀x,‖x‖≤1→χ x=1)
    (hFI:MemLp F 2 μ):
    (∀t:ℝ,Integrable (fun x=>londonGreenCut χ t x*‖F x‖^2) μ) ∧
    Tendsto (fun t:ℝ=>∫x,londonGreenCut χ t x*‖F x‖^2 ∂μ) atTop
      (𝓝 (∫x,‖F x‖^2 ∂μ)):=by
  have hI:Integrable (fun x=>‖F x‖^2) μ:=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hFI
  have hc(t:ℝ):Continuous (fun x=>londonGreenCut χ t x*‖F x‖^2):=by
    unfold londonGreenCut
    fun_prop
  have hdom(t:ℝ)(x:E):‖londonGreenCut χ t x*‖F x‖^2‖≤‖F x‖^2:=by
    unfold londonGreenCut
    rw [Real.norm_of_nonneg (mul_nonneg (h0 _) (sq_nonneg _))]
    simpa using mul_le_mul_of_nonneg_right (h1 (t⁻¹ • x)) (sq_nonneg ‖F x‖)
  refine ⟨fun t=>hI.mono' (hc t).aestronglyMeasurable (Eventually.of_forall (hdom t)),?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun x=>‖F x‖^2) ?_ ?_ hI ?_
  · exact Eventually.of_forall (fun t=>(hc t).aestronglyMeasurable)
  · exact Eventually.of_forall (fun t=>Eventually.of_forall (hdom t))
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ‖x‖] with t ht hx
    have htpos:0<t:=zero_lt_one.trans_le ht
    have H:‖t⁻¹ • x‖≤1:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr htpos)]
      have HH:‖x‖/t≤1:=(div_le_iff₀ htpos).2 (by simpa using hx)
      simpa [div_eq_mul_inv,mul_comm] using HH
    simp [londonGreenCut,hInner _ H]

/-- Green energy from a genuine compact cutoff and its vanishing
cross term, relative only to the classical weak Newton identity
and an ordinary fixed smooth cutoff. -/
theorem actual_london_green_energy_from_weak_newton
    (hDim:Module.finrank ℝ E=3)(ρ Φ χ:E→ℝ)(F g:E→E)(c:ℝ)
    (hΦc:Continuous Φ)(hFc:Continuous F)(hχ:Continuous χ)(hgc:Continuous g)
    (hDΦ:∀x,HasFDerivAt Φ (innerSL ℝ (F x)) x)
    (hDχ:∀x,HasFDerivAt χ (innerSL ℝ (g x)) x)
    (h0:∀x,0≤χ x)(h1:∀x,χ x≤1)(hInner:∀x,‖x‖≤1→χ x=1)
    (hOuter:∀x,2≤‖x‖→χ x=0)
    (hgIn:∀x,‖x‖≤1→g x=0)(hgOut:∀x,2≤‖x‖→g x=0)
    {A B C R Rρ:ℝ}(hA:0≤A)(hB:0≤B)(hC:0≤C)
    (hΦ:∀x,R≤‖x‖→|Φ x|≤A*‖x‖⁻¹)
    (hF:∀x,R≤‖x‖→‖F x‖≤B*(‖x‖⁻¹)^2)
    (hg:∀x,‖g x‖≤C)(hρs:∀x,Rρ≤‖x‖→ρ x=0)
    (hFI:MemLp F 2 μ)(hWeak:LondonWeakNewton μ ρ F c):
    (∫x,‖F x‖^2 ∂μ)=c*(∫x,ρ x*Φ x ∂μ):=by
  obtain ⟨hI,hL⟩:=actual_london_green_cut_energy_limit μ χ F hχ hFc h0 h1 hInner hFI
  obtain ⟨hCI,hCL⟩:=actual_london_green_cross_limit μ hDim Φ F g hΦc hFc hgc hgIn hgOut hA hB hC hΦ hF hg
  have hEq:∀ᶠ t:ℝ in atTop,
      (∫x,londonGreenCut χ t x*‖F x‖^2 ∂μ)+(∫x,londonGreenCross Φ F g t x ∂μ)=
        c*(∫x,ρ x*Φ x ∂μ):=by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop R,eventually_ge_atTop Rρ] with t ht htr htρ
    have htt:0<t:=zero_lt_one.trans_le ht
    obtain ⟨hUc,hVc,hUD,hUs⟩:=actual_london_green_cut_product χ Φ g F hχ hΦc hgc hFc hDχ hDΦ hOuter htt
    have H:=hWeak _ _ hUc hVc hUD ⟨2*t,by positivity,hUs⟩
    have hLeft(x:E):inner ℝ (F x) (londonGreenCut χ t x • F x + Φ x • londonGreenCutGrad g t x)=
        londonGreenCut χ t x*‖F x‖^2+londonGreenCross Φ F g t x:=by
      unfold londonGreenCross
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have hRight(x:E):ρ x*(londonGreenCut χ t x*Φ x)=ρ x*Φ x:=by
      by_cases hx:‖x‖≤t
      · have G:=actual_london_green_cut_geometry χ g h0 h1 hInner hOuter hgIn hgOut hC hg htt x
        rw [(G.2.2.1 hx).1,one_mul]
      · simp [hρs x (htρ.trans (lt_of_not_ge hx).le)]
    simp_rw [hLeft,hRight] at H
    rw [integral_add (hI t) (hCI t ht htr)] at H
    exact H
  have H0:Tendsto (fun t:ℝ=>(∫x,londonGreenCut χ t x*‖F x‖^2 ∂μ)+
      (∫x,londonGreenCross Φ F g t x ∂μ)) atTop (𝓝 (∫x,‖F x‖^2 ∂μ)):=by
    simpa using hL.add hCL
  have H1:Tendsto (fun t:ℝ=>(∫x,londonGreenCut χ t x*‖F x‖^2 ∂μ)+
      (∫x,londonGreenCross Φ F g t x ∂μ)) atTop (𝓝 (c*(∫x,ρ x*Φ x ∂μ))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [hEq] with t H
    exact H.symm
  exact tendsto_nhds_unique H0 H1

#print axioms actual_london_green_cut_energy_limit
#print axioms actual_london_green_energy_from_weak_newton
end
end LondonLower
