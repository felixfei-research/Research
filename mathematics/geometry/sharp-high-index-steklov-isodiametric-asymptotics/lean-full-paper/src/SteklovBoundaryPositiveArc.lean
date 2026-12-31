import SteklovActualProbeLift
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace SharpSteklov
set_option maxHeartbeats 2000000
theorem steklov_chart_segment_positive (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    (i : Fin 4) {a b : ℝ} (hab : a<b) (hI : Icc a b⊆Icc (-1:ℝ) 1) :
    0<steklovBoundaryVolume K (steklovRadialChart K c i '' Icc a b) := by
  let γ:=steklovRadialChart K c i
  let ψ:=steklovSquareChartInv c i
  obtain ⟨C,hC⟩:=steklov_square_chart_inverse_lip K hc i
  obtain ⟨D,hD⟩:=steklov_square_chart_lip K hc i
  have hMeas : MeasurableSet (γ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hD.continuousOn.mono hI)).measurableSet
  have hF : γ '' Icc a b⊆frontier K.carrier := by
    rintro _ ⟨t,ht,rfl⟩;exact steklov_radial_chart_mem K hc i t
  have H := (hC.mono (image_mono hI)).hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one
  have he : ψ '' (γ '' Icc a b)=Icc a b := by
    ext t;constructor
    · rintro ⟨z,⟨s,hs,rfl⟩,rfl⟩
      simpa only [ψ,γ,steklov_square_chart_inv K hc] using hs
    · intro ht
      exact ⟨γ t,mem_image_of_mem _ ht,steklov_square_chart_inv K hc i t⟩
  rw [he,ENNReal.rpow_one,hausdorffMeasure_real,Real.volume_Icc] at H
  have H' : 0<ENNReal.ofReal (b-a):=ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have h0 : 0<Measure.hausdorffMeasure (X:=Plane) 1 (γ '' Icc a b) := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h,mul_zero] at H
    exact (not_le_of_gt H') H
  change 0<(Measure.hausdorffMeasure (X:=Plane) 1).restrict (frontier K.carrier) (γ '' Icc a b)
  rwa [Measure.restrict_apply hMeas,inter_eq_left.mpr hF]

theorem steklov_trace_ae_zero_chart (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {f : Plane→ℝ} (hf : Continuous f) (h0 : f=ᵐ[steklovBoundaryVolume K] 0)
    (i : Fin 4) {t : ℝ} (ht : t∈Ioo (-1:ℝ) 1) : f (steklovRadialChart K c i t)=0 := by
  let γ:=steklovRadialChart K c i
  obtain ⟨D,hD⟩:=steklov_square_chart_lip K hc i
  by_contra hFt
  have hcont : ContinuousWithinAt (f ∘ γ) (Icc (-1:ℝ) 1) t :=
    hf.continuousAt.comp_continuousWithinAt (hD.continuousOn t ⟨ht.1.le,ht.2.le⟩)
  have H : ∀ᶠ s in 𝓝[Icc (-1:ℝ) 1] t,f (γ s)≠0 :=
    hcont.eventually (isOpen_ne.mem_nhds hFt)
  rw [eventually_nhdsWithin_iff] at H
  have H' : ∀ᶠ s in 𝓝 t,f (γ s)≠0 := by
    filter_upwards [H,(Ioo_mem_nhds ht.1 ht.2 : ∀ᶠ s in 𝓝 t,s∈Ioo (-1:ℝ) 1)] with s h1 h2
    exact h1 ⟨h2.1.le,h2.2.le⟩
  obtain ⟨r,hr,hR⟩:=Metric.eventually_nhds_iff.mp H'
  let d:=min (r/2) ((1-t)/2)
  have hd : 0<d:=lt_min (by positivity) (by linarith [ht.2])
  have hdR : d≤r/2 := min_le_left _ _
  have hd1 : d≤(1-t)/2 := min_le_right _ _
  have hI : Icc t (t+d)⊆Icc (-1:ℝ) 1 := by
    intro x hx
    exact ⟨ht.1.le.trans hx.1,by linarith [hx.2,ht.2]⟩
  have hPos:=steklov_chart_segment_positive K hc i (show t<t+d by linarith) hI
  have hS : γ '' Icc t (t+d)⊆{x | f x≠0} := by
    rintro z ⟨x,hx,rfl⟩
    apply hR
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  have hnull : steklovBoundaryVolume K {x | f x≠0}=0 := by
    simpa only [Filter.EventuallyEq,ae_iff,Pi.zero_apply] using h0
  exact (not_lt_of_ge ((measure_mono hS).trans_eq hnull)) hPos
#print axioms steklov_chart_segment_positive
#print axioms steklov_trace_ae_zero_chart
end SharpSteklov
