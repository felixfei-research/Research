import SemidiskPullbackSurface
import Mathlib.MeasureTheory.Covering.OneDim
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

theorem curve_measure_finite {γ:ℝ→Plane} {χ:Plane→ℝ} {I:Set ℝ} {A:NNReal}
    (hI:IsCompact I) (hγ:LipschitzOnWith A γ I) (hχ:Measurable χ)
    (hinv:∀ x∈I,χ (γ x)=x) :
    IsFiniteMeasure (curveSurfacePullback γ χ I) := by
  constructor
  have H:=curveSurfacePullback_upper hI hγ hχ hinv univ
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  exact H.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hI.measure_lt_top)

theorem curve_density_integral {γ:ℝ→Plane} {χ:Plane→ℝ} {I:Set ℝ} {A:NNReal}
    (hI:IsCompact I) (hγ:LipschitzOnWith A γ I) (hχ:Measurable χ)
    (hinv:∀ x∈I,χ (γ x)=x) :
    let ρ:=curveSurfacePullback γ χ I
    Integrable (fun t=>(ρ.rnDeriv volume t).toReal) volume ∧
      ∀ S: Set ℝ,MeasurableSet S→(∫ t in S,(ρ.rnDeriv volume t).toReal)= (ρ S).toReal := by
  let ρ:=curveSurfacePullback γ χ I
  letI:IsFiniteMeasure ρ:=curve_measure_finite hI hγ hχ hinv
  have hac:ρ≪volume:=Measure.absolutelyContinuous_of_le_smul
    ((curveSurfacePullback_upper hI hγ hχ hinv).trans (by
      apply Measure.le_iff.2
      intro S hS
      simp only [Measure.smul_apply,smul_eq_mul]
      exact mul_le_mul_left' (Measure.restrict_le_self S) _))
  have hD:volume.withDensity (ρ.rnDeriv volume)=ρ:=Measure.withDensity_rnDeriv_eq _ _ hac
  have hInt:Integrable (fun t=>(ρ.rnDeriv volume t).toReal) volume:=by
    have H:Integrable (fun _ :ℝ=>(1:ℝ)) ρ:=integrable_const _
    simpa using (integrable_rnDeriv_smul_iff (f:=fun _ :ℝ=>(1:ℝ)) hac).2 H
  refine ⟨hInt,fun S hS=>?_⟩
  have H:=setIntegral_rnDeriv_smul (f:=fun _ :ℝ=>(1:ℝ)) hac hS
  simpa [setIntegral_const,smul_eq_mul,Measure.real,ρ] using H

theorem actual_curve_density_speed {γ:ℝ→Plane} {χ:Plane→ℝ} {a b:ℝ} {A:NNReal}
    (hγ:LipschitzOnWith A γ (Icc a b)) (hχ:Measurable χ)
    (hinv:∀ x∈Icc a b,χ (γ x)=x) :
    let ρ:=curveSurfacePullback γ χ (Icc a b)
    ∀ᵐ t ∂(volume:Measure ℝ),t∈Ioo a b→∀ s:ℝ,0<s →
      (∀ η>0,∃ δ>0,Icc (t-δ) (t+δ)⊆Icc a b ∧
        ∀ x∈Icc (t-δ) (t+δ),∀ y∈Icc (t-δ) (t+δ),
          (s-η)*dist x y≤dist (γ x) (γ y) ∧ dist (γ x) (γ y)≤(s+η)*dist x y) →
      (ρ.rnDeriv volume t).toReal=s := by
  let I:=Icc a b
  let ρ:=curveSurfacePullback γ χ I
  obtain ⟨hInt,hIntegral⟩:=curve_density_integral isCompact_Icc hγ hχ hinv
  let f:ℝ→ℝ:=fun t=>(ρ.rnDeriv volume t).toReal
  let v:=IsUnifLocDoublingMeasure.vitaliFamily (volume:Measure ℝ) 1
  filter_upwards [v.ae_tendsto_average hInt.locallyIntegrable] with t ht hti s hs hLocal
  have hlim:=ht.comp (Real.tendsto_Icc_vitaliFamily_right t)
  have Havg(y:ℝ) (hy:t<y) (hY:Icc t y⊆I) :
      (⨍ z in Icc t y,f z)=(Measure.hausdorffMeasure 1 (γ '' Icc t y)).toReal/(y-t) := by
    rw [setAverage_eq,hIntegral (Icc t y) measurableSet_Icc,
      curveSurfacePullback_apply isCompact_Icc hγ.continuousOn hχ hinv measurableSet_Icc,
      inter_eq_right.mpr hY,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hy.le),smul_eq_mul,div_eq_mul_inv,mul_comm]
  apply le_antisymm
  · by_contra hnot
    let η:=(f t-s)/2
    have hη:0<η:=by dsimp [η];linarith
    obtain ⟨δ,hδ,hsub,hB⟩:=hLocal η hη
    have hBnd:∀ᶠ y:ℝ in 𝓝[>] t,(⨍ z in Icc t y,f z)≤s+η := by
      filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds : 𝓝[>] t≤𝓝 t) (Iio_mem_nhds (by linarith) : Iio (t+δ)∈𝓝 t)] with y hy hyδ
      have hy0:t<y:=hy
      have hY:Icc t y⊆Icc (t-δ) (t+δ):=fun z hz=>⟨by linarith [hz.1],hz.2.trans hyδ.le⟩
      have hLip:LipschitzOnWith (s+η).toNNReal γ (Icc t y):=LipschitzOnWith.of_dist_le_mul (fun x hx z hz=>by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact (hB x (hY hx) z (hY hz)).2)
      have H:=hLip.hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one
      rw [ENNReal.rpow_one,hausdorffMeasure_real,Real.volume_Icc] at H
      have he:((s+η).toNNReal:ℝ≥0∞)*ENNReal.ofReal (y-t)=ENNReal.ofReal ((s+η)*(y-t)):=by
        change ENNReal.ofReal (s+η)*_=_
        rw [ENNReal.ofReal_mul (by positivity)]
      rw [he] at H
      rw [Havg y hy0 (hY.trans hsub)]
      apply (div_le_iff₀ (sub_pos.mpr hy0)).2
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal (mul_nonneg (add_nonneg hs.le hη.le) (sub_nonneg.mpr hy0.le)))
    have H:=le_of_tendsto hlim hBnd
    dsimp [η] at H
    change f t≤_ at H
    linarith
  · by_contra hnot
    let η:=min (s/2) ((s-f t)/2)
    have hη:0<η:=lt_min (by positivity) (by linarith)
    have hsmall:s-η>0:=by dsimp [η];linarith [min_le_left (s/2) ((s-f t)/2)]
    obtain ⟨δ,hδ,hsub,hB⟩:=hLocal η hη
    have hBnd:∀ᶠ y:ℝ in 𝓝[>] t,s-η≤(⨍ z in Icc t y,f z) := by
      filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds : 𝓝[>] t≤𝓝 t) (Iio_mem_nhds (by linarith) : Iio (t+δ)∈𝓝 t)] with y hy hyδ
      have hy0:t<y:=hy
      have hY:Icc t y⊆Icc (t-δ) (t+δ):=fun z hz=>⟨by linarith [hz.1],hz.2.trans hyδ.le⟩
      have hYI:=hY.trans hsub
      have hL:=curveSurfacePullback_lower (I:=Icc t y) isCompact_Icc (hγ.mono hYI) hχ
        (fun x hx=>hinv x (hYI hx)) hsmall (fun x hx z hz=>(hB x (hY hx) z (hY hz)).1) univ
      rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,
        curveSurfacePullback_apply isCompact_Icc (hγ.mono hYI).continuousOn hχ
          (fun x hx=>hinv x (hYI hx)) MeasurableSet.univ,inter_univ,Real.volume_Icc,←ENNReal.ofReal_mul hsmall.le] at hL
      have Htop:Measure.hausdorffMeasure 1 (γ '' Icc t y)<⊤:=by
        have H:=(hγ.mono hYI).hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one
        rw [ENNReal.rpow_one,hausdorffMeasure_real,Real.volume_Icc] at H
        exact H.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
      rw [Havg y hy0 hYI]
      apply (le_div_iff₀ (sub_pos.mpr hy0)).2
      exact (ENNReal.toReal_ofReal (mul_nonneg hsmall.le (sub_nonneg.mpr hy0.le))).symm.le.trans (ENNReal.toReal_mono Htop.ne hL)
    have H:=ge_of_tendsto hlim hBnd
    change s-η≤f t at H
    dsimp [η] at H
    linarith [min_le_right (s/2) ((s-f t)/2)]

#print axioms curve_measure_finite
#print axioms curve_density_integral
#print axioms actual_curve_density_speed
end SemidiskPhysical
