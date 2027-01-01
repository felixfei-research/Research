import RobinCapsuleSignedFTC
import RobinCapsuleBulkFubini
import RobinCapsuleAxialLine
import RobinCompactLipLineDeriv
import RobinCompactSmoothNeighborhood
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 3200000
theorem cap_projected_boundary_compact (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2)
    {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f) (hfc:HasCompactSupport f):
    (∫ z,(capsuleNormal d D ε z 0)^2*f z ∂surfaceMeasure (capsuleActualCentered d D ε hε hD))=
      ε^(d+1)*(∫ y in ball (0:CrossSection d) 1,halfHeight y*
        (f (capCrossPull d ε (D/2-ε+ε*halfHeight y,y))+f (capCrossPull d ε (-(D/2-ε+ε*halfHeight y),y)))) := by
  let K:=capsuleActualCentered d D ε hε hD
  let v:=EuclideanSpace.single (0:Fin (d+2)) (1:ℝ)
  let h (z:Ambient d):=capSignedNormal D ε (capsuleAxial d z)*f z
  obtain ⟨C,hC⟩:=cap_signed_normal_lip D ε
  have hA:LipschitzWith ‖capCoordinate (0:Fin (d+2))‖₊ (capsuleAxial d):=(capCoordinate (0:Fin (d+2))).lipschitz
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hfc hf le_rfl
  obtain ⟨M₀,hM₀⟩:=hfc.exists_bound_of_continuousOn hf.continuous.continuousOn
  let M:=max M₀ 0
  have hM:0≤M:=le_max_right _ _
  have hB (x:Ambient d):|f x|≤M:=by
    by_cases hx:x∈tsupport f
    · change |f x|≤max M₀ 0
      exact (show |f x|≤M₀ from hM₀ x hx).trans (le_max_left _ _)
    · have hz:=notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds
      simp [hz,hM]
  have hh:=bounded_lipschitz_mul (hC.comp hA) hL zero_le_one hM (fun x=>cap_signed_normal_bound D ε _) hB
  have hhc:HasCompactSupport h:=hfc.mul_left
  have hI:=compact_lip_lineDeriv_integrable hh hhc v
  have H:=radial_surface_green_literal K.region K.inside (by omega) v hh hhc hI
  have Hsur:(∫ z,outwardCovector K.region K.center z v*h z ∂surfaceMeasure K)=∫ z,(capsuleNormal d D ε z 0)^2*f z ∂surfaceMeasure K:=by
    apply integral_congr_ae
    filter_upwards [capsule_outward_normal_ae d hε hD,radial_surface_supported K] with z hn hz
    change outwardCovector (capsuleActualRegion d D ε hε hD) 0 z v*h z=_
    rw [hn]
    have HN:(innerSL ℝ (capsuleNormal d D ε z)) v=capsuleNormal d D ε z 0:=by
      change ⟪capsuleNormal d D ε z,EuclideanSpace.single 0 (1:ℝ)⟫_ℝ=_
      simp [EuclideanSpace.inner_single_right]
    rw [HN]
    unfold h
    rw [cap_signed_normal_frontier d hε hD hz]
    ring
  change (∫ z in actualCapsule d D ε,lineDeriv ℝ h z v)=(∫ z,outwardCovector K.region K.center z v*h z ∂surfaceMeasure K) at H
  rw [Hsur] at H
  change (∫ z,(capsuleNormal d D ε z 0)^2*f z ∂surfaceMeasure K)=_
  rw [←H]
  have hI':IntegrableOn (fun z=>lineDeriv ℝ h z v) (actualCapsule d D ε) volume:=hI.integrableOn
  rw [cap_normalized_fubini d hε hD hI']
  have hFub:= (cap_normalized_pull_integrable d hε hD (F:=fun z=>lineDeriv ℝ h z v) hI.integrableOn).prod_left_ae
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_mono Measure.restrict_le_self hFub] with y hy hIy
  let a:=D/2-ε
  let r:=ε*halfHeight y
  let g (x:ℝ):=f (capCrossPull d ε (x,y))
  have hg:ContDiff ℝ 1 g:=hf.comp ((cap_axial_chart_smooth (ε•y)).of_le (by simp))
  have hY:0<r:=by
    unfold r
    apply mul_pos hε
    unfold halfHeight
    have H:‖y‖<1:=by simpa [mem_ball,dist_zero_right] using hy
    exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg y])
  have hYr:r≤ε:=mul_le_of_le_one_right hε.le (height_le_one y)
  have HE (x:ℝ):lineDeriv ℝ h (capCrossPull d ε (x,y)) v=deriv (fun t=>capSignedNormal D ε t*g t) x:=by
    change lineDeriv ℝ h (capAxialChart (ε•y) x) v=_
    rw [cap_axial_chart_lineDeriv (ε•y) h x]
    rfl
  have hIy':IntegrableOn (fun x=>lineDeriv ℝ h (capCrossPull d ε (x,y)) v) (Ioo (-(a+r)) (a+r)) volume:=by
    apply (integrable_indicator_iff measurableSet_Ioo).1
    apply hIy.congr
    exact ae_of_all _ fun x=>by
      change (capNormalizedRegion d D ε).indicator ((fun z=>lineDeriv ℝ h z v)∘capCrossPull d ε) (x,y)=_
      by_cases hx:x∈Ioo (-(a+r)) (a+r)
      · rw [indicator_of_mem hx,indicator_of_mem (show (x,y)∈capNormalizedRegion d D ε from ⟨hy,hx⟩)];rfl
      · rw [indicator_of_notMem hx,indicator_of_notMem (show (x,y)∉capNormalizedRegion d D ε from fun H=>hx H.2)]
  have hInt:IntegrableOn (deriv (fun x=>capSignedNormal D ε x*g x)) (Icc (-(a+r)) (a+r)) volume:=by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    simpa only [HE] using hIy'
  simp_rw [HE]
  rw [cap_signed_slice_FTC hε hD hY hYr hg hInt]
  change r/ε*(g (a+r)+g (-(a+r)))=halfHeight y*_
  unfold r g a
  rw [mul_div_cancel_left₀ _ hε.ne']
#print axioms cap_projected_boundary_compact
end RobinFull
