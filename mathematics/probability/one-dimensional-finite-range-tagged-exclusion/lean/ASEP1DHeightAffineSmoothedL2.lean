import ASEP1DHeightAffineTerminalMemLp
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem heightAffineDifference_terminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (hZell:∀z∈S,|z|≤(ell:ℤ)) (y:ℝ) (T:NNReal),
      ρ*(∫a,(heightAffineDifference S p ρ N y T a T)^2∂pathLaw S ρ hρ hρ1 p hp)≤
        3*(ρ*(T:ℝ)*heightKernelSecondMoment S p/N+
          (S.card:ℝ)*(∑z∈S,(p z*(z:ℝ))^2)*2*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)+
          ρ*((T:ℝ)*heightAffineDriftBound S p ρ N)^2):=by
  obtain ⟨C,hC,H⟩:=heightAffineQuadratic_terminalL2 S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨C,hC,?_⟩
  intro N ell hN hell hZell y T
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let c:=heightCharacteristic S ρ p
  let V:=heightAffineClipBox N y c T
  let M:=labMovingFieldMartingale S (labCurrentSupport S V) p (heightMovingField S V N (heightAffineClip y c T)) T
  let Q:=fun a=>∫v in 0..(T:ℝ),heightAffineQuadratic S V p ρ N y c a v
  let D:=fun a=>heightAffineDifference S p ρ N y T a T
  let B:=(T:ℝ)*heightAffineDriftBound S p ρ N
  have hM:=heightMovingField_terminalL2 S V hS ρ hρ hρ1 p hp hpos N hN (heightAffineClip y c T) |c| (abs_nonneg _) (heightAffineClip_lipschitz y c T) (heightAffineClipBox_support N y c T) T
  have hD:MemLp D 2 μ:=heightAffineDifference_memLp S hS ρ hρ hρ1 p hp hpos N hN y T
  have he:∀a,Q a=∑z∈S,p z*(z:ℝ)*heightMovingPairIntegral S ρ N y c T z a T:=fun a=>heightAffineQuadratic_integral_decompose S p ρ hρ hρ1 N hN y c T T le_rfl a
  have hQ:MemLp Q 2 μ:=by
    rw [show Q=(fun a=>∑z∈S,p z*(z:ℝ)*heightMovingPairIntegral S ρ N y c T z a T) from funext he]
    exact memLp_finset_sum S (fun z hz=>(heightMovingPairIntegral_memLp S ρ hρ hρ1 p hp N hN y c T T z).const_mul (p z*(z:ℝ)))
  have hDi:Integrable (fun a=>D a^2) μ:=(memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
  have hMi:Integrable (fun a=>M a^2) μ:=(memLp_two_iff_integrable_sq hM.1.aestronglyMeasurable).mp hM.1
  have hQi:Integrable (fun a=>Q a^2) μ:=(memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).mp hQ
  have hB:0≤B:=by
    have hMoment:0≤heightKernelSecondMoment S p:=Finset.sum_nonneg (fun z _=>mul_nonneg (hp z) (sq_nonneg _))
    unfold B heightAffineDriftBound
    positivity
  have HH:(∫a,D a^2∂μ)≤∫a,3*(M a^2+Q a^2+B^2)∂μ:=by
    apply integral_mono_ae hDi (((hMi.add hQi).add (integrable_const (B^2))).const_mul 3)
    filter_upwards [heightAffineTransport_errorAE S hS ρ hρ hρ1 p hp N hN y T] with a ha
    have H:=ha T le_rfl
    change |D a-M a+Q a|≤B at H
    have Hsq:(D a-M a+Q a)^2≤B^2:=by
      have H':= (sq_le_sq₀ (abs_nonneg _) hB).mpr H
      simpa only [sq_abs] using H'
    change D a^2≤3*(M a^2+Q a^2+B^2)
    have h1:=sq_nonneg ((D a-M a+Q a)-M a)
    have h2:=sq_nonneg ((D a-M a+Q a)+Q a)
    have h3:=sq_nonneg (M a+Q a)
    nlinarith
  have hsum:Integrable (fun a=>M a^2+Q a^2) μ:=hMi.add hQi
  rw [integral_const_mul,integral_add hsum (integrable_const (B^2)),integral_add hMi hQi,integral_const] at HH
  simp [Measure.real] at HH
  have H1:=hM.2
  have H2:=H N ell hN hell hZell y c T
  change (∫a,M a^2∂μ)≤_ at H1
  change ρ*(∫a,Q a^2∂μ)≤_ at H2
  change ρ*(∫a,D a^2∂μ)≤_
  have H3:=mul_le_mul_of_nonneg_left HH hρ.le
  have H4:=mul_le_mul_of_nonneg_left H1 hρ.le
  unfold B at *
  calc
    _≤_:=H3
    _=3*(ρ*(∫a,M a^2∂μ)+ρ*(∫a,Q a^2∂μ)+ρ*((T:ℝ)*heightAffineDriftBound S p ρ N)^2):=by ring
    _≤3*(ρ*((T:ℝ)*heightKernelSecondMoment S p/N)+(S.card:ℝ)*(∑z∈S,(p z*(z:ℝ))^2)*2*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/N+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)+ρ*((T:ℝ)*heightAffineDriftBound S p ρ N)^2):=mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add H4 H2) _) (by norm_num)
    _=_:=by ring
#print axioms heightAffineDifference_terminalL2
end
end ASEP1D
