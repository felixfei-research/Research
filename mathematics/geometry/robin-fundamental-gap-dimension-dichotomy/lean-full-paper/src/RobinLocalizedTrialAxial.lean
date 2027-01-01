import RobinLocalizedTrialGradient
import RobinLocalizedModeDerivatives
import RobinStripAE
import RobinGlobalWeakBoth
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1900000
def localizedModeAxial (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (g:ℝ→ℝ) (z:Point 2):=
  deriv g (euclideanX z)*cos (localizedModeFrequency K β hβ (euclideanX z)*(euclideanY z-localizedModeMidline K β hβ (euclideanX z)))-
    g (euclideanX z)*sin (localizedModeFrequency K β hβ (euclideanX z)*(euclideanY z-localizedModeMidline K β hβ (euclideanX z)))*
      (deriv (localizedModeFrequency K β hβ) (euclideanX z)*(euclideanY z-localizedModeMidline K β hβ (euclideanX z))-
        localizedModeFrequency K β hβ (euclideanX z)*deriv (localizedModeMidline K β hβ) (euclideanX z))
theorem localized_clamped_axial_value (K:DiameterAlignedBody) {β l t:ℝ} (hβ:0<β)
    {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g) (hSupp:tsupport g⊆Ioo l t)
    {z:Point 2} (hz:z∈(localizedRegion K β hβ).carrier)
    (hD:euclideanX z∈Ioo l t→DifferentiableAt ℝ (localizedModeFrequency K β hβ) (euclideanX z) ∧
      DifferentiableAt ℝ (localizedModeMidline K β hβ) (euclideanX z)) :
    lineDeriv ℝ (localizedClampedTrial K β hβ l t g) z (EuclideanSpace.single (0:Fin 2) 1)=localizedModeAxial K β hβ g z := by
  let x:=euclideanX z
  let y:=euclideanY z
  have hY:y∈Icc (-1:ℝ) 1:=abs_le.mp (localized_region_box K hβ hz).2
  by_cases hx:x∈Ioo l t
  · rw [←planeCart_reconstruct z,physical_line_deriv_x]
    have hd:=hD hx
    have h:=(clamped_mode_hasDeriv_x hx hY hd.1.hasDerivAt hd.2.hasDerivAt ((hg.differentiable (by norm_num)) x).hasDerivAt).deriv
    change deriv (fun s=>clampedModeTrial l t (localizedModeFrequency K β hβ) (localizedModeMidline K β hβ) g (planeCart s y)) x=localizedModeAxial K β hβ g (planeCart x y)
    rw [h]
    simp [localizedModeAxial,planeCart_x,planeCart_y,x,y]
  · have hX:x∉tsupport g:=fun h=>hx (hSupp h)
    have hN:∀ᶠ s in 𝓝 x,g s=0:=by
      filter_upwards [((isClosed_closure (s:=Function.support g)).isOpen_compl.mem_nhds hX : (tsupport g)ᶜ∈𝓝 x)] with s hs
      exact Function.notMem_support.mp (fun h=>hs (subset_tsupport _ h))
    have hg0:g x=0:=hN.self_of_nhds
    have hgD:deriv g x=0:=by
      rw [Filter.EventuallyEq.deriv_eq hN]
      simp
    have hEq:∀ᶠ s in 𝓝 x,localizedClampedTrial K β hβ l t g (planeCart s y)=0:=by
      filter_upwards [hN] with s hs
      simp [localizedClampedTrial,clampedModeTrial,planeCart_x,hs]
    rw [←planeCart_reconstruct z,physical_line_deriv_x]
    change deriv (fun s=>localizedClampedTrial K β hβ l t g (planeCart s y)) x=_
    rw [Filter.EventuallyEq.deriv_eq hEq]
    change g (euclideanX z)=0 at hg0
    change deriv g (euclideanX z)=0 at hgD
    simp [localizedModeAxial,planeCart_x,planeCart_y,hg0,hgD]
theorem localized_global_trial_axial (K:DiameterAlignedBody) {β l t:ℝ} (hβ:0<β)
    {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g) (hSupp:tsupport g⊆Ioo l t)
    {L:NNReal} (hLip:LipschitzWith L (localizedClampedTrial K β hβ l t g))
    (v:H1 (localizedRegion K β hβ))
    (hm:(H1Mass (localizedRegion K β hβ) v:Point 2→ℝ)=ᵐ[BulkMeasure (localizedRegion K β hβ).carrier] localizedModeTrial K β hβ g)
    (hD:∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→DifferentiableAt ℝ (localizedModeFrequency K β hβ) x ∧
      DifferentiableAt ℝ (localizedModeMidline K β hβ) x) :
    (globalPartial (localizedRegion K β hβ) v 0:Point 2→ℝ)=ᵐ[volume]
      (localizedRegion K β hβ).carrier.indicator (localizedModeAxial K β hβ g) := by
  let D:=localizedRegion K β hβ
  have hs:∀ x∉Icc l t,g x=0:=fun x hx=>Function.notMem_support.mp (fun h=>hx (Ioo_subset_Icc_self (hSupp (subset_tsupport _ h))))
  have hp:=localized_trial_gradient K hβ hs hLip v hm 0
  have hP:∀ᵐ z ∂(volume:Measure (Point 2)),z∈D.carrier→partialMap D.carrier 0 v.val z=
    lineDeriv ℝ (localizedClampedTrial K β hβ l t g) z (EuclideanSpace.single (0:Fin 2) 1):=(ae_restrict_iff' D.open_carrier.measurableSet).mp hp
  filter_upwards [zero_extend_ae D (partialMap D.carrier 0 v.val),hP,plane_x_ae hD] with z hz hp hDz
  change globalPartial D v 0 z=D.carrier.indicator (partialMap D.carrier 0 v.val) z at hz
  change _=D.carrier.indicator _ z
  rw [hz]
  by_cases hZ:z∈D.carrier
  · rw [indicator_of_mem hZ,indicator_of_mem hZ,hp hZ]
    exact localized_clamped_axial_value K hβ hg hSupp hZ hDz
  · simp [hZ]
theorem localized_global_trial_mass (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    {g:ℝ→ℝ} (v:H1 (localizedRegion K β hβ))
    (hm:(H1Mass (localizedRegion K β hβ) v:Point 2→ℝ)=ᵐ[BulkMeasure (localizedRegion K β hβ).carrier] localizedModeTrial K β hβ g) :
    (globalH1Mass (localizedRegion K β hβ) v:Point 2→ℝ)=ᵐ[volume]
      (localizedRegion K β hβ).carrier.indicator (localizedModeTrial K β hβ g) := by
  let D:=localizedRegion K β hβ
  have hM:∀ᵐ z ∂(volume:Measure (Point 2)),z∈D.carrier→H1Mass D v z=localizedModeTrial K β hβ g z:=(ae_restrict_iff' D.open_carrier.measurableSet).mp hm
  filter_upwards [zero_extend_ae D (H1Mass D v),hM] with z hz hm
  change globalH1Mass D v z=D.carrier.indicator (H1Mass D v) z at hz
  change _=D.carrier.indicator _ z
  rw [hz]
  by_cases hZ:z∈D.carrier
  · simp [hZ,hm hZ]
  · simp [hZ]
#print axioms localized_clamped_axial_value
#print axioms localized_global_trial_axial
#print axioms localized_global_trial_mass
end RobinFull
