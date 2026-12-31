import SemidiskActualWronskianNonneg
import SemidiskAngularQuotientLip
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem actual_physical_angular_comparison {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (o n:Point) (hn':n∈UnitNormals)
    (hs:∀ z∈Ω,0≤(spatialToLocal o n z).2) {k j:ℝ} (hk:0<k) (hj:0<j)
    (hkEq:k^2=firstLambda Ω) (hFirst:∀ r∈Ioo 0 j,0<j1 r)
    (hT:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Tendsto (fun r:ℝ=>(∫ q,φ (r⁻¹•spatialToLocal o n q) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r)
        (𝓝[>] 0) (𝓝 (actualNormalFlux ho hb hn hconv u hu o*(∫ x:ℝ,φ (x,0))))) :
    ∀ r∈Ioo (0:ℝ) (j/k), (Real.pi*actualNormalFlux ho hb hn hconv u hu o/k)*scaledJ k r≤
      angularMoment (chartFunction (interiorRep u) o n) r := by
  let Q:=chartFunction (interiorRep u) o n
  let A:=angularMoment Q
  let J:=scaledJ k
  let Jp:=scaledJ₁ k
  let g:=actualNormalFlux ho hb hn hconv u hu o
  obtain ⟨⟨C,hC⟩,hZ⟩:=physical_rotated_halfplane ho hb hn hconv u hu o n hn' hs
  have h0:Q 0=0:=hZ 0 le_rfl
  have hR:0<j/k:=div_pos hj hk
  have hJ:∀ r∈Ioo (0:ℝ) (j/k),0<J r:=by
    intro r hr
    exact hFirst _ ⟨mul_pos hk hr.1,by nlinarith only [(lt_div_iff₀ hk).mp hr.2]⟩
  have hWeak:∀ η:ℝ→ℝ,ContDiff ℝ ∞ η→(∀ r,0≤η r)→tsupport η⊆Ioo 0 (j/k)→
      (∫ r,angularW A J (deriv A) Jp r*deriv η r)≤0:=by
    intro η hη hηp hηs
    exact smooth_wronskian_sign_test hC k hη hR hηs
      (actual_angular_weak ho hb hn hconv u hu o n hn' hs hkEq hR (fun r hr=>(hJ r hr).le) hη hηp hηs)
  have hW:=smooth_weak_nonneg (actual_angular_W_locallyIntegrable hC k) hR
    (actual_angular_W_near hC h0 hk hj) hWeak
  have hAr:∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) (j/k)),HasDerivAt A (deriv A r) r:=
    (actual_angular_deriv_ae hC).filter_mono (ae_mono Measure.restrict_le_self)
  have hMono:=quotient_mono_of_ae_wr A J (deriv A) Jp (j/k) hJ (fun r _=>scaledJ_hasDeriv k r)
    hAr (actual_angular_quotient_lip hC hk hFirst) hW
  have hFlat:=actual_flat_tangent ho hb hn hconv u hu o n hn' hs hT
  have hLim:=angular_quotient_limit Q hC.continuous k g hk hFlat
  intro r hr
  have hsmall:∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 (j/k) ∧ t≤r:=by
    have H:∀ᶠ t:ℝ in 𝓝 0,t<r:=Iio_mem_nhds hr.1
    filter_upwards [self_mem_nhdsWithin,H.filter_mono nhdsWithin_le_nhds] with t ht htr
    exact ⟨⟨ht,htr.trans hr.2⟩,htr.le⟩
  have H:Real.pi*g/k≤A r/J r:=le_of_tendsto hLim (hsmall.mono (fun t ht=>hMono ht.1 hr ht.2))
  exact (le_div_iff₀ (hJ r hr)).1 H

theorem actual_physical_chart_overlap {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (o n:Point) (hn':n∈UnitNormals)
    (hs:∀ z∈Ω,0≤(spatialToLocal o n z).2) {k j:ℝ} (hk:0<k) (hj:0<j)
    (hkEq:k^2=firstLambda Ω) (hz:j1 j=0) (hFirst:∀ r∈Ioo 0 j,0<j1 r)
    (hT:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Tendsto (fun r:ℝ=>(∫ q,φ (r⁻¹•spatialToLocal o n q) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r)
        (𝓝[>] 0) (𝓝 (actualNormalFlux ho hb hn hconv u hu o*(∫ x:ℝ,φ (x,0))))) :
    actualNormalFlux ho hb hn hconv u hu o/fluxCap k j≤∫ p,interiorRep u p*rigidMode k j o n p := by
  let Q:=chartFunction (interiorRep u) o n
  let g:=actualNormalFlux ho hb hn hconv u hu o
  obtain ⟨⟨C,hC⟩,hZ⟩:=physical_rotated_halfplane ho hb hn hconv u hu o n hn' hs
  have hA:=actual_physical_angular_comparison ho hb hn hconv u hu o n hn' hs hk hj hkEq hFirst hT
  have hI:=actual_inner_product_lower_from_angular hC.continuous hk hj hz hFirst hA
  have hFlux:g/fluxCap k j=2*normFactor k j*g/k:=by unfold fluxCap;rw [div_div_eq_mul_div,mul_comm g]
  change g/fluxCap k j≤_
  rw [hFlux]
  refine hI.trans_eq ?_
  have hMP:=localToSpatial_measurePreserving o n hn'
  let F:=fun p=>interiorRep u p*rigidMode k j o n p
  have hF:Continuous F:=(interiorRep_continuous ho hb hn hconv u hu).mul
    ((semidiskExtended_continuous hk hz).comp (by unfold spatialToLocal;fun_prop))
  have hMap:=integral_map hMP.measurable.aemeasurable
    (hF.aestronglyMeasurable (μ:=Measure.map (localToSpatial o n) volume))
  rw [hMP.map_eq] at hMap
  rw [hMap]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Q,chartFunction,Function.comp_apply,F,rigidMode,to_from_spatial_inverse o n p hn']

#print axioms actual_physical_angular_comparison
#print axioms actual_physical_chart_overlap
end SemidiskPhysical
