import ASEP1DHeightBoxRemovalL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightAffinePointDifference (S:Finset ℤ) (p:ℤ→ℝ) (ρ y:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  actualCenteredHeight S ρ p a ⌊y+heightCharacteristic S ρ p*t⌋ t-actualCenteredHeight S ρ p a ⌊y⌋ 0
theorem heightAffinePointDifference_terminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (hZell:∀z∈S,|z|≤(ell:ℤ)) (y:ℝ) (T:NNReal),
      ρ*(∫a,(heightAffinePointDifference S p ρ y a T)^2∂pathLaw S ρ hρ hρ1 p hp)≤
      9*(ρ*(T:ℝ)*heightKernelSecondMoment S p/N+
          (S.card:ℝ)*(∑z∈S,(p z*(z:ℝ))^2)*2*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)+
          ρ*((T:ℝ)*heightAffineDriftBound S p ρ N)^2)+6*ρ*(1-ρ)*N:=by
  obtain ⟨C,hC,H⟩:=heightAffineDifference_terminalL2 S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨C,hC,?_⟩
  intro N ell hN hell hZell y T
  let c:=heightCharacteristic S ρ p
  let V:=heightAffineClipBox N y c T
  let D:=fun a=>heightAffineDifference S p ρ N y T a T
  let E:=fun a=>heightBoxPointError S V ρ p N (y+c*T) a T
  let F:=fun a=>heightBoxPointError S V ρ p N y a 0
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hV0:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V:=by
    have H:=heightAffineClipBox_support N y c T 0
    simpa [heightAffineClip] using H
  have hVT:Finset.Icc ⌊y+c*T⌋ (⌊y+c*T⌋+(N:ℤ))⊆V:=by
    have H:=heightAffineClipBox_support N y c T T
    simpa [heightAffineClip] using H
  have hD:=heightAffineDifference_memLp S hS ρ hρ hρ1 p hp hpos N hN y T
  have hE:=heightBoxPointError_terminalL2 S V hS hSym ρ hρ hρ1 p hp hpos N hN (y+c*T) hVT T
  have hF:=heightBoxPointError_terminalL2 S V hS hSym ρ hρ hρ1 p hp hpos N hN y hV0 0
  have hD':Integrable (fun a=>D a^2) μ:=(memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
  have hE':Integrable (fun a=>E a^2) μ:=(memLp_two_iff_integrable_sq hE.1.aestronglyMeasurable).mp hE.1
  have hF':Integrable (fun a=>F a^2) μ:=(memLp_two_iff_integrable_sq hF.1.aestronglyMeasurable).mp hF.1
  have hDE:MemLp (fun a=>D a-E a+F a) 2 μ:=(hD.sub hE.1).add hF.1
  have hDE':Integrable (fun a=>(D a-E a+F a)^2) μ:=(memLp_two_iff_integrable_sq hDE.aestronglyMeasurable).mp hDE
  have he:∀a,heightAffinePointDifference S p ρ y a T=D a-E a+F a:=by intro a;unfold heightAffinePointDifference D E F heightAffineDifference heightBoxPointError c V;ring
  simp_rw [he]
  change ρ*(∫a,(D a-E a+F a)^2∂μ)≤_
  have H1:(∫a,(D a-E a+F a)^2∂μ)≤∫a,3*(D a^2+E a^2+F a^2)∂μ:=by
    apply integral_mono hDE' (((hD'.add hE').add hF').const_mul 3)
    intro a
    change (D a-E a+F a)^2≤3*(D a^2+E a^2+F a^2)
    nlinarith [sq_nonneg (D a+E a),sq_nonneg (D a-F a),sq_nonneg (E a+F a)]
  have hsum:Integrable (fun a=>D a^2+E a^2) μ:=hD'.add hE'
  rw [integral_const_mul,integral_add hsum hF',integral_add hD' hE'] at H1
  have H3:=H N ell hN hell hZell y T
  have H4:=mul_le_mul_of_nonneg_left H1 hρ.le
  change ρ*(∫a,D a^2∂μ)≤_ at H3
  have HE:ρ*(∫a,E a^2∂μ)≤ρ*(1-ρ)*N:=hE.2
  have HF:ρ*(∫a,F a^2∂μ)≤ρ*(1-ρ)*N:=hF.2
  calc
    _≤_:=H4
    _=3*(ρ*(∫a,D a^2∂μ)+ρ*(∫a,E a^2∂μ)+ρ*(∫a,F a^2∂μ)):=by ring
    _≤3*((3*(ρ*(T:ℝ)*heightKernelSecondMoment S p/N+(S.card:ℝ)*(∑z∈S,(p z*(z:ℝ))^2)*2*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/N+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)+ρ*((T:ℝ)*heightAffineDriftBound S p ρ N)^2))+ρ*(1-ρ)*N+ρ*(1-ρ)*N):=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add H3 HE) HF) (by norm_num)
    _=_:=by ring
#print axioms heightAffinePointDifference_terminalL2
end
end ASEP1D
