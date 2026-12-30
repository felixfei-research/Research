import ASEP1DHeightFiniteProcessMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightKernelAbsMoment (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=∑z∈S,|p z*(z:ℝ)|
theorem heightAffineQuadratic_maximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (hZell:∀z∈S,|z|≤(ell:ℤ)) (y c:ℝ) (T:NNReal) (ε:ℝ) (hε:0<ε),
      ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε < |∫v in 0..(t:ℝ),heightAffineQuadratic S (heightAffineClipBox N y c T) p ρ N y c a v|}≤
        ENNReal.ofReal ((S.card:ℝ)*4*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)*
          (1+heightKernelAbsMoment S p)^2/ε^2):=by
  obtain ⟨C,hC,H⟩:=heightMovingPair_maximal S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨C,hC,?_⟩
  intro N ell hN hell hZell y c T ε hε
  let A:=4*(C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)+(T:ℝ)^2*heightBlockAverageVarianceBound ρ N ell)/
    (ε/(1+heightKernelAbsMoment S p))^2
  have hW:0≤heightKernelAbsMoment S p:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hA:0≤A:=by unfold A heightBlockAverageVarianceBound;positivity
  have h(z:ℤ)(hz:z∈S):ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp)
    {a|∃t:NNReal,t≤T∧ε/(1+heightKernelAbsMoment S p) < |heightMovingPairIntegral S ρ N y c T z a t|}≤ENNReal.ofReal A:=by
    have hδ:0<ε/(1+heightKernelAbsMoment S p):=by positivity
    exact H N ell hN hell y c T z (fun he=>hS (he ▸ hz)) (hZell z hz) _ hδ
  have HH:=heightFiniteProcess_maximal (pathLaw S ρ hρ hρ1 p hp) ρ hρ.le S (fun z=>p z*(z:ℝ))
    (heightMovingPairIntegral S ρ N y c T) T ε A hε hA h
  have hsub:{a|∃t:NNReal,t≤T∧ε < |∫v in 0..(t:ℝ),heightAffineQuadratic S (heightAffineClipBox N y c T) p ρ N y c a v|}⊆
      {a|∃t:NNReal,t≤T∧ε < |∑z∈S,p z*(z:ℝ)*heightMovingPairIntegral S ρ N y c T z a t|}:=by
    rintro a ⟨t,ht,ha⟩
    exact ⟨t,ht,by rw [←heightAffineQuadratic_integral_decompose S p ρ hρ hρ1 N hN y c T t ht a];exact ha⟩
  apply (mul_le_mul_left' (measure_mono hsub) _).trans
  apply HH.trans
  apply ENNReal.ofReal_le_ofReal
  unfold A
  rw [div_pow,div_div_eq_mul_div]
  ring_nf
  exact le_rfl
#print axioms heightAffineQuadratic_maximal
end
end ASEP1D
