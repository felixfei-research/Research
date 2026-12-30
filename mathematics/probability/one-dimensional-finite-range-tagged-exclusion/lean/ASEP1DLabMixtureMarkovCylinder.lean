import ASEP1DLabWeightedGlobalZero
import ASEP1DGenericCondExpOrthogonality
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def labCurrentSigma (S:Finset ℤ) (s:NNReal):MeasurableSpace (LabTrajectory):=
  MeasurableSpace.comap ((fun a:LabTrajectory=>a s)) inferInstance
theorem labCurrentSigma_lePast (S:Finset ℤ) (s:NNReal):
    labCurrentSigma S s≤labPast s:=
  (labPast_eval s s le_rfl).comap_le
theorem labCurrentEval_measurable (S:Finset ℤ) (s:NNReal):
    @Measurable _ _ (labCurrentSigma S s) _ ((fun a:LabTrajectory=>a s)):=by
  unfold labCurrentSigma
  intro B hB
  exact ⟨B,hB,rfl⟩
theorem labMixtureMarkov_cylinder (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (B:Set (LabTrajectory))
    (hB:@MeasurableSet _ (labPast s) B)
    (m:ℕ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport (ambientRadius L m) F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫a in B,F (a t) ∂labMixtureLaw S ρ hρ hρ1 p hp)
      =∫a,@clippedConditional _ MeasurableSpace.pi (labCurrentSigma S s) (labMixtureLaw S ρ hρ hρ1 p hp) B a*F (a t) ∂labMixtureLaw S ρ hρ hρ1 p hp:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let σ:=labCurrentSigma S s
  let f:=B.indicator (fun _=>(1:ℝ))
  let c:=@clippedConditional _ MeasurableSpace.pi σ μ B
  let g:=fun a=>f a-c a
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability S ρ hρ hρ1 p hp
  have hσ:σ≤labPast s:=labCurrentSigma_lePast S s
  have hσ0:σ ≤ (MeasurableSpace.pi:MeasurableSpace (LabTrajectory)):=hσ.trans (labPast_le s)
  have hB0:@MeasurableSet _ MeasurableSpace.pi B:=labPast_le s B hB
  have hf:@Measurable _ ℝ (labPast s) _ f:=measurable_const.indicator hB
  have hc:@Measurable _ ℝ (labPast s) _ c:=(@clippedConditional_measurable _ MeasurableSpace.pi σ μ B).mono hσ le_rfl
  have hg:@Measurable _ _ (labPast s) _ g:=hf.sub hc
  have hgK:∀a,|g a|≤1:=by
    intro a
    obtain ⟨h0,h1⟩:=@clippedConditional_bounds _ MeasurableSpace.pi σ μ B a
    change |f a-c a|≤1
    rw [abs_le]
    change 0≤c a at h0
    change c a≤1 at h1
    unfold f
    by_cases h:a∈B<;>simp [h]<;>constructor<;>linarith
  have hs:∀n:ℕ,∀G:(ℤ→Bool)→ℝ,labPhysicalSupport (ambientRadius L n) G→Measurable G→∀E:ℝ,(∀η,|G η|≤E)→labMixtureWeightedMean S ρ hρ hρ1 p hp g G s=0:=by
    intro n G hG hGM E hE
    exact @clippedConditional_orthogonal _ MeasurableSpace.pi σ hσ0 μ _ B hB0 (fun a:LabTrajectory=>G (a s)) (hGM.comp (labCurrentEval_measurable S s)).stronglyMeasurable E (fun a=>hE _)
  have H:=labMixtureWeightedMean_globalZero S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s t hst g hg 1 (by norm_num) hgK hs m F hF hM C hC
  have hFt:Integrable (fun a=>F (a t)) μ:=
    Integrable.of_bound (hM.comp (show @Measurable LabTrajectory (ℤ→Bool) MeasurableSpace.pi MeasurableSpace.pi (fun a=>a t) from measurable_pi_apply t)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
  have hfBound:∀ᵐa∂μ,‖f a‖≤1:=Eventually.of_forall fun a=>by unfold f;by_cases h:a∈B<;>simp [h]
  have hfI:Integrable (fun a=>f a*F (a t)) μ:=hFt.bdd_mul' (hf.mono (labPast_le s) le_rfl).stronglyMeasurable.aestronglyMeasurable hfBound
  have hcI:Integrable (fun a=>c a*F (a t)) μ:=hFt.bdd_mul' (hc.mono (labPast_le s) le_rfl).stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (@clippedConditional_bounds _ MeasurableSpace.pi σ μ B a).1]; exact (@clippedConditional_bounds _ MeasurableSpace.pi σ μ B a).2)
  change (∫a,(f a-c a)*F (a t) ∂μ)=0 at H
  simp_rw [sub_mul] at H
  rw [integral_sub hfI hcI] at H
  have H':(∫a,f a*F (a t) ∂μ)=∫a in B,F (a t) ∂μ:=by
    rw [←integral_indicator hB0]
    apply integral_congr_ae
    exact Eventually.of_forall fun a=>by unfold f;by_cases h:a∈B<;>simp [h]
  exact (H'.symm.trans (sub_eq_zero.mp H))
#print axioms labCurrentSigma_lePast
#print axioms labCurrentEval_measurable
#print axioms labMixtureMarkov_cylinder
end
end ASEP1D
