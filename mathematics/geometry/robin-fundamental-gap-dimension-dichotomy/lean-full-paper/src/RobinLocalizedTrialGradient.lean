import RobinLocalizedTrialFormula
import RobinActualGraphInjective
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1800000
def localizedClampedTrial (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (l t:ℝ) (g:ℝ→ℝ):=
  clampedModeTrial l t (localizedModeFrequency K β hβ) (localizedModeMidline K β hβ) g
theorem localized_clamped_trial_lip (K:DiameterAlignedBody) {β l t:ℝ} (hβ:0<β)
    (hlt:l≤t) (hW:∀ s∈Icc l t,1/2≤localizedWidth K β hβ s)
    (hS:∀ s∈Icc l t,localizedAxial K β hβ s∈Ioo (0:ℝ) 1)
    {L:NNReal} (hR:LipschitzOnWith L (localizedRoof K β hβ) (Icc l t))
    (hF:LipschitzOnWith L (localizedFloor K β hβ) (Icc l t))
    {g:ℝ→ℝ} {G:ℝ} {Lg:NNReal} (hg:LipschitzWith Lg g) (hG:0≤G) (hB:∀ x,|g x|≤G) :
    ∃ L':NNReal,LipschitzWith L' (localizedClampedTrial K β hβ l t g) := by
  have he:0<alignedThickness K:=(aligned_thickness_spec K).2.1
  have hMid:LipschitzOnWith ((L+L)*((2:NNReal)⁻¹)) (localizedModeMidline K β hβ) (Icc l t):=by
    have hA:((L:ℝ)+(L:ℝ)).toNNReal=L+L:=by rw [Real.toNNReal_add (show (0:ℝ)≤L by positivity) (show (0:ℝ)≤L by positivity)];simp
    have H:=real_lip_div_const (by positivity : (0:ℝ)≤(L:ℝ)+(L:ℝ)) (show LipschitzOnWith ((L:ℝ)+(L:ℝ)).toNNReal (fun x=>localizedRoof K β hβ x+localizedFloor K β hβ x) (Icc l t) from hA.symm ▸ (hR.add hF)) (by norm_num : (0:ℝ)<2)
    convert H using 1
    ext
    simp [div_eq_mul_inv]
  have hWidth:LipschitzOnWith (L+L) (localizedWidth K β hβ) (Icc l t):=by
    rw [show localizedWidth K β hβ=(fun x=>localizedRoof K β hβ x-localizedFloor K β hβ x) from funext (localized_width_eq_graphs K hβ)]
    exact hR.sub hF
  have hFreq:LipschitzOnWith ((8*π).toNNReal*(L+L)) (localizedModeFrequency K β hβ) (Icc l t):=
    (moving_frequency_lipschitz (mul_pos hβ he)).comp hWidth (fun x hx=>hW x hx)
  have hM (x:ℝ) (hx:x∈Icc l t):|localizedModeMidline K β hβ x|≤1:=by
    have H:=(localized_graphs_on_interval K hβ hS).2.2 x hx
    unfold localizedModeMidline
    exact abs_le.mpr ⟨by linarith [H.1,H.2.2.1],by linarith [H.2.1,H.2.2.2]⟩
  exact clamped_mode_trial_lipschitz hlt hFreq hMid hg (by positivity : 0≤2*π) zero_le_one hG
    (fun x hx=>by have H:=moving_frequency_abs (mul_pos hβ he) (hW x hx);rw [localizedModeFrequency,abs_of_nonneg H.1];exact H.2) hM hB
theorem localized_clamped_trial_eq (K:DiameterAlignedBody) {β l t:ℝ} (hβ:0<β)
    {g:ℝ→ℝ} (hSupp:∀ x∉Icc l t,g x=0)
    {z:Point 2} (hz:z∈(localizedRegion K β hβ).carrier) :
    localizedClampedTrial K β hβ l t g z=localizedModeTrial K β hβ g z := by
  have hY:euclideanY z∈Icc (-1:ℝ) 1:=abs_le.mp (localized_region_box K hβ hz).2
  by_cases hx:euclideanX z∈Icc l t
  · simp [localizedClampedTrial,clampedModeTrial,localizedModeTrial,mode_clamp_eq hx,mode_clamp_eq hY]
  · simp [localizedClampedTrial,clampedModeTrial,localizedModeTrial,hSupp _ hx]
theorem localized_trial_gradient (K:DiameterAlignedBody) {β l t:ℝ} (hβ:0<β)
    {g:ℝ→ℝ} (hSupp:∀ x∉Icc l t,g x=0) {L:NNReal}
    (hLip:LipschitzWith L (localizedClampedTrial K β hβ l t g))
    (v:H1 (localizedRegion K β hβ))
    (hm:(H1Mass (localizedRegion K β hβ) v:Point 2→ℝ)=ᵐ[BulkMeasure (localizedRegion K β hβ).carrier] localizedModeTrial K β hβ g) :
    ∀ i:Fin 2,(partialMap (localizedRegion K β hβ).carrier i v.val:Point 2→ℝ)=ᵐ[BulkMeasure (localizedRegion K β hβ).carrier]
      fun z=>lineDeriv ℝ (localizedClampedTrial K β hβ l t g) z (EuclideanSpace.single i 1) := by
  let D:=localizedRegion K β hβ
  obtain ⟨w,hW,hP⟩:=lipschitz_physical_H1 D hLip
  have hEq: v=w:=by
    apply actual_H1_mass_injective D
    apply Lp.ext
    filter_upwards [hm,hW,ae_restrict_mem D.open_carrier.measurableSet] with z hz hw hZ
    change H1Mass D v z=H1Mass D w z
    rw [hz,hw,localized_clamped_trial_eq K hβ hSupp hZ]
  rw [hEq]
  exact hP
#print axioms localized_clamped_trial_lip
#print axioms localized_clamped_trial_eq
#print axioms localized_trial_gradient
end RobinFull
