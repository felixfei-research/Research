import ASEP1DHeightQuadraticMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
def heightAffineDifference (S:Finset ℤ) (p:ℤ→ℝ) (ρ:ℝ) (N:ℕ) (y:ℝ) (T:NNReal)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  let c:=heightCharacteristic S ρ p
  let V:=heightAffineClipBox N y c T
  heightBoxPhysicalAverage S V ρ p N (y+c*t) a t-heightBoxPhysicalAverage S V ρ p N y a 0
def heightAffineDriftBound (S:Finset ℤ) (p:ℤ→ℝ) (ρ:ℝ) (N:ℕ):ℝ:=
  2*((1+ρ)*heightKernelSecondMoment S p+|heightCharacteristic S ρ p|)/N
theorem heightAffineDifference_maximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (hZell:∀z∈S,|z|≤(ell:ℤ)) (y:ℝ) (T:NNReal) (ε:ℝ) (hε:0<ε)
      (hdet:(T:ℝ)*heightAffineDriftBound S p ρ N≤ε/3),
      ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε < |heightAffineDifference S p ρ N y T a t|}≤
      ENNReal.ofReal (ρ*36*(T:ℝ)*heightKernelSecondMoment S p/N/ε^2+
        (S.card:ℝ)*36*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)*
          (1+heightKernelAbsMoment S p)^2/ε^2):=by
  obtain ⟨C,hC,H⟩:=heightAffineQuadratic_maximal S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨C,hC,?_⟩
  intro N ell hN hell hZell y T ε hε hdet
  let c:=heightCharacteristic S ρ p
  let V:=heightAffineClipBox N y c T
  let M:=fun a t=>labMovingFieldMartingale S (labCurrentSupport S V) p (heightMovingField S V N (heightAffineClip y c T)) t a
  let Q:=fun a (t:NNReal)=>∫v in 0..(t:ℝ),heightAffineQuadratic S V p ρ N y c a v
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let U:={a|∃t:NNReal,t≤T∧ε/3 < |M a t|}
  let W:={a|∃t:NNReal,t≤T∧ε/3 < |Q a t|}
  have hMoment:0≤heightKernelSecondMoment S p:=Finset.sum_nonneg (fun z _=>mul_nonneg (hp z) (sq_nonneg _))
  have hB:0≤heightAffineDriftBound S p ρ N:=by
    unfold heightAffineDriftBound
    positivity
  have hsub:∀ᵐa∂μ,a∈{a|∃t:NNReal,t≤T∧ε < |heightAffineDifference S p ρ N y T a t|}→a∈U∪W:=by
    filter_upwards [heightAffineTransport_errorAE S hS ρ hρ hρ1 p hp N hN y T] with a ha
    rintro ⟨t,ht,h⟩
    have h1:=ha t ht
    change |heightAffineDifference S p ρ N y T a t-M a t+Q a t|≤(t:ℝ)*heightAffineDriftBound S p ρ N at h1
    have hh:(t:ℝ)*heightAffineDriftBound S p ρ N≤ε/3:=(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hB).trans hdet
    by_cases hM:ε/3 < |M a t|
    · exact Or.inl ⟨t,ht,hM⟩
    · apply Or.inr
      refine ⟨t,ht,?_⟩
      have htri:|heightAffineDifference S p ρ N y T a t|≤
        |heightAffineDifference S p ρ N y T a t-M a t+Q a t|+|M a t|+|Q a t|:=by
        have h2:=abs_add_le (heightAffineDifference S p ρ N y T a t-M a t+Q a t) (M a t-Q a t)
        rw [show heightAffineDifference S p ρ N y T a t-M a t+Q a t+(M a t-Q a t)=heightAffineDifference S p ρ N y T a t by ring] at h2
        linarith [abs_sub (M a t) (Q a t)]
      linarith
  have hM:=heightMovingField_maximal S V hS ρ hρ hρ1 p hp hpos N hN (heightAffineClip y c T) |c| (abs_nonneg _)
    (heightAffineClip_lipschitz y c T) (heightAffineClipBox_support N y c T) T (ε/3) (by positivity)
  have hQ:=H N ell hN hell hZell y c T (ε/3) (by positivity)
  let A:=4*(T:ℝ)*heightKernelSecondMoment S p/N/(ε/3)^2
  let D:=(S.card:ℝ)*4*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)*(1+heightKernelAbsMoment S p)^2/(ε/3)^2
  have hA:0≤A:=by unfold A;positivity
  have hD:0≤D:=by unfold D heightBlockAverageVarianceBound;positivity
  change μ U≤ENNReal.ofReal A at hM
  change ENNReal.ofReal ρ*μ W≤ENNReal.ofReal D at hQ
  change ENNReal.ofReal ρ*μ _≤_
  calc
    _≤ENNReal.ofReal ρ*μ (U∪W):=mul_le_mul_left' (measure_mono_ae hsub) _
    _≤ENNReal.ofReal ρ*(μ U+μ W):=mul_le_mul_left' (measure_union_le _ _) _
    _=ENNReal.ofReal ρ*μ U+ENNReal.ofReal ρ*μ W:=by rw [mul_add]
    _≤ENNReal.ofReal ρ*ENNReal.ofReal A+ENNReal.ofReal D:=add_le_add (mul_le_mul_left' hM _) hQ
    _=ENNReal.ofReal (ρ*A+D):=by rw [←ENNReal.ofReal_mul hρ.le,←ENNReal.ofReal_add (mul_nonneg hρ.le hA) hD]
    _≤_:=by apply ENNReal.ofReal_le_ofReal;unfold A D;ring_nf;exact le_rfl
#print axioms heightAffineDifference_maximal
end
end ASEP1D
