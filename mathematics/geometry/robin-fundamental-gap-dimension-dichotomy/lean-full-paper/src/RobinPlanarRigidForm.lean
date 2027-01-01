import RobinPlanarRigidSurface
import RobinGradientEnergy
import RobinFixedSmoothTrial
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff
namespace RobinFull
open EndoConnected SharpSteklov
set_option maxHeartbeats 1000000
theorem robin_smooth_Q_readout (K : CenteredRegion 2) (β : ℝ) (f : Point 2→ℝ) (hf : ContDiff ℝ 1 f) :
    robinActualQ K β (H1SmoothValue K.region f hf)=(∫ z,gradientSq f z ∂BulkMeasure K.region.carrier)+β*(∫ z,f z^2 ∂surfaceMeasure K) := by
  let u:=H1SmoothValue K.region f hf
  have hG : Integrable (gradientSq f) (BulkMeasure K.region.carrier) :=
    (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet
      (gradient_sq_continuous hf)).integrable (by norm_num)
  have hI : ENNReal.ofReal (∫ z,gradientSq f z ∂BulkMeasure K.region.carrier)=
      ENNReal.ofReal (∑ i : Fin 2,‖partialMap K.region.carrier i u.val‖^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ (gradient_sq_nonneg f))]
    exact smooth_energy_norm K.region hf
  have hgrad : (∫ z,gradientSq f z ∂BulkMeasure K.region.carrier)=∑ i : Fin 2,‖partialMap K.region.carrier i u.val‖^2 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (gradient_sq_nonneg f)) (Finset.sum_nonneg (fun i _=>sq_nonneg _))).mp hI
  have htrace : ‖H1Trace K u‖^2=∫ z,f z^2 ∂surfaceMeasure K := by
    rw [endo_Lp_norm_sq]
    have he : (fun z=>H1Trace K u z)=ᵐ[surfaceMeasure K] f:=H1_smooth_trace_ae K f hf
    exact integral_congr_ae (he.pow_const 2)
  change (∑ i : Fin 2,‖partialMap K.region.carrier i u.val‖^2)+β*‖H1Trace K u‖^2=_
  rw [←hgrad,htrace]
theorem rigid_gradientSq (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) (z : Point 2) :
    gradientSq (f∘robinRigidHomeo U b) z=gradientSq f (robinRigidHomeo U b z) := by
  have H:=steklov_affine_sim_gradient 1 U b hf z
  have he : (robinRigidHomeo U b:Point 2→Point 2)=steklovAffineSim 1 U b := by
    funext z; simp [robin_rigid_apply,steklovAffineSim]
  rw [←he,one_pow,one_mul] at H
  simpa [gradientSq,Fin.sum_univ_two,bulkPartial,steklovSmoothGradientSq,steklovPartial] using H
theorem rigid_smooth_Q (K : CenteredRegion 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) (β : ℝ)
    (f : Point 2→ℝ) (hf : ContDiff ℝ 1 f) :
    robinActualQ (rigidCentered K U b) β (H1SmoothValue (rigidRegion K.region U b)
      (f∘robinRigidHomeo U b) (hf.comp ((robin_rigid_contDiff U b).of_le (by norm_num))))=
    robinActualQ K β (H1SmoothValue K.region f hf) := by
  let J:=rigidCentered K U b
  change robinActualQ J β (H1SmoothValue J.region (f∘robinRigidHomeo U b) _)=_
  rw [robin_smooth_Q_readout,robin_smooth_Q_readout]
  simp_rw [rigid_gradientSq U b hf]
  change (∫ z,gradientSq f (robinRigidHomeo U b z) ∂BulkMeasure (rigidRegion K.region U b).carrier)+
    β*(∫ z,f (robinRigidHomeo U b z)^2 ∂surfaceMeasure (rigidCentered K U b))=_
  rw [(robin_rigid_bulk K.region U b).integral_comp (robinRigidHomeo U b).measurableEmbedding (gradientSq f),
    (robin_rigid_surface K U b).integral_comp (robinRigidHomeo U b).measurableEmbedding (fun z=>f z^2)]
theorem rigid_smooth_mass_inner (K : CenteredRegion 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2)
    (f g : Point 2→ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ⟪H1Mass (rigidRegion K.region U b) (H1SmoothValue (rigidRegion K.region U b)
      (f∘robinRigidHomeo U b) (hf.comp ((robin_rigid_contDiff U b).of_le (by norm_num)))),
      H1Mass (rigidRegion K.region U b) (H1SmoothValue (rigidRegion K.region U b)
      (g∘robinRigidHomeo U b) (hg.comp ((robin_rigid_contDiff U b).of_le (by norm_num))))⟫_ℝ =
    ⟪H1Mass K.region (H1SmoothValue K.region f hf),H1Mass K.region (H1SmoothValue K.region g hg)⟫_ℝ := by
  let J:=rigidRegion K.region U b
  let T:=robinRigidHomeo U b
  rw [L2.inner_def,L2.inner_def]
  have h1 : (∫ z,H1Mass J (H1SmoothValue J (g∘T) (hg.comp ((robin_rigid_contDiff U b).of_le (by norm_num)))) z*
      H1Mass J (H1SmoothValue J (f∘T) (hf.comp ((robin_rigid_contDiff U b).of_le (by norm_num)))) z ∂BulkMeasure J.carrier)=
      ∫ z,g (T z)*f (T z) ∂BulkMeasure J.carrier :=
    integral_congr_ae ((H1_smooth_mass_ae J _ _).mul (H1_smooth_mass_ae J _ _))
  have h2 : (∫ z,H1Mass K.region (H1SmoothValue K.region g hg) z*H1Mass K.region (H1SmoothValue K.region f hf) z ∂BulkMeasure K.region.carrier)=
      ∫ z,g z*f z ∂BulkMeasure K.region.carrier :=
    integral_congr_ae ((H1_smooth_mass_ae K.region _ _).mul (H1_smooth_mass_ae K.region _ _))
  change (∫ z,H1Mass J (H1SmoothValue J (g∘T) _) z*H1Mass J (H1SmoothValue J (f∘T) _) z ∂BulkMeasure J.carrier)=
    ∫ z,H1Mass K.region (H1SmoothValue K.region g hg) z*H1Mass K.region (H1SmoothValue K.region f hf) z ∂BulkMeasure K.region.carrier
  rw [h1,h2]
  exact (robin_rigid_bulk K.region U b).integral_comp (robinRigidHomeo U b).measurableEmbedding (fun z=>g z*f z)
#print axioms robin_smooth_Q_readout
#print axioms rigid_gradientSq
#print axioms rigid_smooth_Q
#print axioms rigid_smooth_mass_inner
end RobinFull
