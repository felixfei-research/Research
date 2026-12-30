import ASEP1DHeightTwoProcessL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem heightMovingPairIntegral_memLp (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (N:ℕ) (hN:0<N) (y c:ℝ) (T t:NNReal) (z:ℤ):
    MemLp (fun a=>heightMovingPairIntegral S ρ N y c T z a t) 2 (pathLaw S ρ hρ hρ1 p hp):=
  heightMovingIntegral_memLp S ρ hρ hρ1 p hp t (fun v η=>heightMovingPair ρ N y c T z v.toNNReal η)
    (heightMovingPair_measurable ρ N y c T z) 1 (fun v η=>heightMovingPair_bound ρ hρ hρ1 N hN y c T v.toNNReal z η)
theorem heightMovingPairIntegral_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N:ℕ) (hN:0<N) (y c:ℝ) (T t:NNReal) (z:ℤ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    |heightMovingPairIntegral S ρ N y c T z a t|≤t:=by
  unfold heightMovingPairIntegral
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(t:ℝ)) (C:=1)
    (f:=fun v=>heightMovingPair ρ N y c T z v.toNNReal (actualLabOccupation S a v.toNNReal))
    (fun v hv=>by rw [Real.norm_eq_abs];exact heightMovingPair_bound ρ hρ hρ1 N hN y c T v.toNNReal z _)
  simpa [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg t)] using H
theorem heightAffineQuadratic_terminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (hZell:∀z∈S,|z|≤(ell:ℤ)) (y c:ℝ) (T:NNReal),
      ρ*(∫a,(∫v in 0..(T:ℝ),heightAffineQuadratic S (heightAffineClipBox N y c T) p ρ N y c a v)^2∂pathLaw S ρ hρ hρ1 p hp)≤
        (S.card:ℝ)*(∑z∈S,(p z*(z:ℝ))^2)*2*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell):=by
  obtain ⟨C,hC,H⟩:=heightMovingPair_terminalL2 S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨C,hC,?_⟩
  intro N ell hN hell hZell y c T
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun z a=>p z*(z:ℝ)*heightMovingPairIntegral S ρ N y c T z a T
  let B:=2*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/N+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)
  have hf(z:ℤ):MemLp (f z) 2 μ:=(heightMovingPairIntegral_memLp S ρ hρ hρ1 p hp N hN y c T T z).const_mul (p z*(z:ℝ))
  have hi(z:ℤ):Integrable (fun a=>(f z a)^2) μ:=(memLp_two_iff_integrable_sq (hf z).aestronglyMeasurable).mp (hf z)
  have hF:=memLp_finset_sum S (fun z hz=>hf z)
  have hI:Integrable (fun a=>(∑z∈S,f z a)^2) μ:=(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have HH:(∫a,(∑z∈S,f z a)^2∂μ)≤(S.card:ℝ)*∑z∈S,∫a,(f z a)^2∂μ:=by
    rw [←integral_finset_sum _ (fun z hz=>hi z),←integral_const_mul]
    exact integral_mono hI ((integrable_finset_sum _ (fun z hz=>hi z)).const_mul _) (fun a=>finiteSum_square_le S (fun z=>f z a))
  have he:∀a,(∫v in 0..(T:ℝ),heightAffineQuadratic S (heightAffineClipBox N y c T) p ρ N y c a v)=∑z∈S,f z a:=
    fun a=>heightAffineQuadratic_integral_decompose S p ρ hρ hρ1 N hN y c T T le_rfl a
  simp_rw [he]
  change ρ*(∫a,(∑z∈S,f z a)^2∂μ)≤_
  apply (mul_le_mul_of_nonneg_left HH hρ.le).trans
  have HH':∀z∈S,ρ*(∫a,(f z a)^2∂μ)≤(p z*(z:ℝ))^2*B:=by
    intro z hz
    have hz0:z≠0:=fun he=>hS (he ▸ hz)
    have HZ:=H N ell hN hell y c T z hz0 (hZell z hz)
    unfold f
    simp_rw [mul_pow,integral_const_mul]
    have H':=(mul_le_mul_of_nonneg_left HZ (sq_nonneg (p z*(z:ℝ))))
    convert H' using 1 <;> ring
  calc
    _=(S.card:ℝ)*∑z∈S,ρ*(∫a,(f z a)^2∂μ):=by rw [←Finset.mul_sum];ring
    _≤(S.card:ℝ)*∑z∈S,(p z*(z:ℝ))^2*B:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum HH') (Nat.cast_nonneg _)
    _=_:=by rw [←Finset.sum_mul];unfold B;ring
#print axioms heightAffineQuadratic_terminalL2
end
end ASEP1D
