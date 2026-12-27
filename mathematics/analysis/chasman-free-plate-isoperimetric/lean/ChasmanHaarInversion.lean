import ChasmanActualHaarIdempotent

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1000000

/-- Proof of inversion invariance of normalized compact Haar measure
from left invariance alone, using the bounded indicator Fubini identity. -/
theorem plate_haar_inversion_preserving (d:ℕ):
    MeasurePreserving (fun R:PlateOG d=>R⁻¹) (plateOGHaar d) (plateOGHaar d):=by
  let ν:=plateOGHaar d
  refine ⟨measurable_inv,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_inv hs]
  let f:PlateOG d→ℝ:=s.indicator 1
  have hf:Measurable f:=measurable_const.indicator hs
  let g:PlateOG d×PlateOG d→ℝ:=fun z=>f (z.1⁻¹*z.2)
  letI:SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ):=by
    change SecondCountableTopology (Fin d→Fin d→ℝ)
    infer_instance
  letI:SecondCountableTopology (PlateOG d):=by
    have hSub:Topology.IsInducing (fun R:PlateOG d=>(R:Matrix (Fin d) (Fin d) ℝ)):=Topology.IsInducing.subtypeVal
    exact hSub.secondCountableTopology
  have hg:Measurable g:=hf.comp ((continuous_inv.comp continuous_fst).mul continuous_snd).measurable
  have hB:∀R,‖f R‖≤(1:ℝ):=by
    intro R;by_cases h:R∈s <;> simp [f,Set.indicator_of_mem,Set.indicator_of_notMem,h]
  have hI:Integrable g (ν.prod ν):=(integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (Eventually.of_forall (fun z=>hB (z.1⁻¹*z.2)))
  have E₁(R:PlateOG d):(∫S,g (R,S) ∂ν)=∫S,f S ∂ν:=
    (measurePreserving_mul_left ν R⁻¹).integral_comp (MeasurableEquiv.mulLeft R⁻¹).measurableEmbedding f
  have E₂(S:PlateOG d):(∫R,g (R,S) ∂ν)=∫R,f R⁻¹ ∂ν:=by
    have H: (∫R,f ((S*R)⁻¹*S) ∂ν)=∫R,f (R⁻¹*S) ∂ν:=
      (measurePreserving_mul_left ν S).integral_comp (MeasurableEquiv.mulLeft S).measurableEmbedding
        (fun R=>f (R⁻¹*S))
    simp only [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at H
    exact H.symm
  have J: (∫R,∫S,g (R,S) ∂ν ∂ν)=∫S,∫R,g (R,S) ∂ν ∂ν:=
    (integral_prod g hI).symm.trans (integral_prod_symm g hI)
  simp_rw [E₁,E₂] at J
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at J
  have fI:(fun R:PlateOG d=>f R⁻¹)=((fun R:PlateOG d=>R⁻¹) ⁻¹' s).indicator 1:=by
    funext R;by_cases h:R⁻¹∈s <;> simp [f,Set.indicator_of_mem,Set.indicator_of_notMem,h]
  rw [fI,integral_indicator_one (hs.preimage measurable_inv)] at J
  change (∫R,s.indicator (1:PlateOG d→ℝ) R ∂ν)=ν.real ((fun R:PlateOG d=>R⁻¹) ⁻¹' s) at J
  rw [integral_indicator_one hs] at J
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top ν s)).mp J.symm

lemma plate_trace_weight_inversion (d:ℕ)(R:PlateOG d):
    plateTraceWeight d R⁻¹=plateTraceWeight d R:=by
  unfold plateTraceWeight
  rw [plate_ortho_inv_matrix]
  rfl

#print axioms plate_haar_inversion_preserving
#print axioms plate_trace_weight_inversion
end
end ChasmanFreePlate
