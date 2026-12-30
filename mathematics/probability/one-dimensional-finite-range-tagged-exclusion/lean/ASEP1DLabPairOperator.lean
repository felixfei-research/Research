import ASEP1DLabGeneratorLinear
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
abbrev LabPathL2 (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):=Lp ℝ 2 (labMixtureLaw S ρ hρ hρ1 p hp)
def labObservedMP (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal):
    MeasurePreserving (fun a:LabTrajectory=>a t) (labMixtureLaw S ρ hρ hρ1 p hp) (palmMeasure ρ hρ hρ1):=
  ⟨measurable_pi_apply t,labMixture_stationary S hS hSym ρ hρ hρ1 p hp hpos t⟩
def labObservedPullback (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal):
    LineL2 ρ hρ hρ1→ₗᵢ[ℝ]LabPathL2 S ρ hρ hρ1 p hp:=
  Lp.compMeasurePreservingₗᵢ ℝ _ (labObservedMP S hS hSym ρ hρ hρ1 p hp hpos t)
def labPairOperator (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal):
    LineL2 ρ hρ hρ1→L[ℝ]LineL2 ρ hρ hρ1:=
  pullbackPairOperator (labObservedPullback S hS hSym ρ hρ hρ1 p hp hpos 0) (labObservedPullback S hS hSym ρ hρ hρ1 p hp hpos t)
theorem labPairOperator_contract (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal) (f:LineL2 ρ hρ hρ1):
    ‖labPairOperator S hS hSym ρ hρ hρ1 p hp hpos t f‖≤‖f‖:=pullbackPairOperator_contraction _ _ _
theorem labPairOperator_pairCylinder (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (t:NNReal) (H F:LineCylinderSpace):
    inner ℝ (lineCylinderToLp ρ hρ hρ1 H) (labPairOperator S hS hSym ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))=
      labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>H.1 (a 0)) F.1 t:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let U:=labObservedPullback S hS hSym ρ hρ hρ1 p hp hpos 0
  let P:=labObservedPullback S hS hSym ρ hρ hρ1 p hp hpos t
  let h:=lineCylinderToLp ρ hρ hρ1 H
  let f:=lineCylinderToLp ρ hρ hρ1 F
  change inner ℝ h (pullbackPairOperator U P f)=_
  rw [pullbackPairOperator_pair,L2.inner_def]
  have h1:((U h):_→ℝ)=ᵐ[μ](fun a=>h (a 0)):=Lp.coeFn_compMeasurePreserving h (labObservedMP S hS hSym ρ hρ hρ1 p hp hpos 0)
  have h2:((P f):_→ℝ)=ᵐ[μ](fun a=>f (a t)):=Lp.coeFn_compMeasurePreserving f (labObservedMP S hS hSym ρ hρ hρ1 p hp hpos t)
  have h3:(fun a:LabTrajectory=>h (a 0))=ᵐ[μ](fun a=>H.1 (a 0)):=
    (MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 H)).comp_tendsto (labObservedMP S hS hSym ρ hρ hρ1 p hp hpos 0).quasiMeasurePreserving.tendsto_ae
  have h4:(fun a:LabTrajectory=>f (a t))=ᵐ[μ](fun a=>F.1 (a t)):=
    (MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F)).comp_tendsto (labObservedMP S hS hSym ρ hρ hρ1 p hp hpos t).quasiMeasurePreserving.tendsto_ae
  apply integral_congr_ae
  filter_upwards [h1,h2,h3,h4] with a ha hb hc hd
  rw [ha,hb,hc,hd]
  simp [mul_comm]
theorem labPairOperator_DynkinCylinder (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (H F:LineCylinderSpace) (t:NNReal):
    inner ℝ (lineCylinderToLp ρ hρ hρ1 H) (labPairOperator S hS hSym ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))-inner ℝ (lineCylinderToLp ρ hρ hρ1 H) (lineCylinderToLp ρ hρ hρ1 F)=
      ∫v in 0..(t:ℝ),inner ℝ (lineCylinderToLp ρ hρ hρ1 H) (labPairOperator S hS hSym ρ hρ hρ1 p hp hpos v.toNNReal
        (lineCylinderToLp ρ hρ hρ1 (labGeneratorLinear S p hp L hL hZ F))):=by
  let R:=physicalCylinderRadius F
  have hRF:=physicalCylinderRadius_spec F
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  obtain ⟨hHM,⟨K,hK⟩,_⟩:=H.2
  have hK0:0≤K:=(abs_nonneg _).trans (hK default)
  let g:LabTrajectory→ℝ:=fun a=>H.1 (a 0)
  have hg:@Measurable _ _ (labPast 0) _ g:=hHM.comp (labPast_eval 0 0 le_rfl)
  have H0:=labMixtureWeightedMean_Dynkin S hS hSym ρ hρ hρ1 p hp hpos R L hRF.1 hL hZ F.1 (orderSupport_to_labSupport _ _ hRF.2) hM C hC 0 t (zero_le _) g hg K hK0 (fun a=>hK _)
  have hInner:inner ℝ (lineCylinderToLp ρ hρ hρ1 H) (lineCylinderToLp ρ hρ hρ1 F)=labMixtureWeightedMean S ρ hρ hρ1 p hp g F.1 0:=by
    rw [labCylinder_inner_integral,labMixture_currentCovariance S hS hSym ρ hρ hρ1 p hp hpos 0 H.1 F.1 hHM hM]
  rw [labPairOperator_pairCylinder,hInner]
  simp_rw [labPairOperator_pairCylinder,labGeneratorLinear_evalRadius S p hp L R hL hRF.1 hZ F (orderSupport_to_labSupport _ _ hRF.2)]
  exact H0
#print axioms labObservedMP
#print axioms labPairOperator_contract
#print axioms labPairOperator_pairCylinder
#print axioms labPairOperator_DynkinCylinder
end
end ASEP1D
