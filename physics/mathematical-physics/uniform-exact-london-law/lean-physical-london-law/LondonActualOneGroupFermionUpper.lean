import LondonActualOrderedPairIndex
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [LinearOrder S] {I:Type*} [Fintype I]

/-- End-to-end physical normalized single-group trial upper bound,
for every normalized complex spin tensor. The literal wave is
fermionic, both complex parts are weak H¹, and the exact full
clamped Coulomb Hamiltonian expectation satisfies the quantitative
R24 estimate with no residual support, domain, antisymmetry,
spin normalization, or pair-counting assumption. The physical
near-optimal C6 pair inequality remains the stated input. -/
theorem actual_london_one_group_fermionic_upper
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)(hχ'in:∀t≤(1/20:ℝ),χ' t=0)
    {J:ℝ}(hJ:0≤J)(hJd:∀t,|χ' t|≤J)
    (s:S→ℝ)(hs:∀i,0<s i)(y:S→E)
    (ψ:LondonOrderedPair S→E→E→ℝ)(hψ:∀p,ContDiff ℝ 1 (fun z:E×E=>ψ p z.1 z.2))
    (hL:∀p x z,ψ p (-x) z= -ψ p x z)(hRt:∀p x z,ψ p x (-z)= -ψ p x z)
    {L K:ℝ}(hLp:0≤L)(hK:0≤K)(hLs:∀i,L≤s i/20)
    (hSuppL:∀p x z,L≤‖x‖→ψ p x z=0)(hSuppR:∀p x z,L≤‖z‖→ψ p x z=0)
    (hNormψ:∀p,(∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ)≤K)
    {R M δ C6 ε:ℝ}(hR:0<R)(hM:0≤M)(hδ:0≤δ)(hC:0≤C6)(hε:0≤ε)
    (hSep:∀(i j:S),i≠j→(R≤‖y j-y i‖))
    (hDist:∀(i j:S),i≠j→(s i≤‖y j-y i‖))
    (hCard:(Fintype.card (LondonOrderedPair S):ℝ)≤M)
    (hβ:∀i,1/2≤londonGroundCutMass μ χ (s i))
    (hTail:∀i,londonGroundTail (s i)≤δ)
    (hNear:∀p:LondonOrderedPair S, C6-ε≤2*(∫z:E×E,londonC6Source μ
        (‖y (londonPairSecond p)-y (londonPairFirst p)‖⁻¹ • (y (londonPairSecond p)-y (londonPairFirst p))) z*ψ p z.1 z.2 ∂μ.prod μ)-
      londonPairAtomicForm μ b (ψ p))
    (ζ:(S→Fin 2)→ℂ)(hζ:(∑t:S→Fin 2,‖ζ t‖^2)=1):
    let φ:=fun i:S=>londonGroundCutOrbital μ χ (s i)
    let r:=fun i j:S=>‖y j-y i‖
    let W:=londonCorrelatedGroupTrial μ φ ψ londonPairFirst londonPairSecond r
    let W6:=∑p:LondonOrderedPair S,((r (londonPairFirst p) (londonPairSecond p))^6)⁻¹
    let CErr:=6144*L^3*R⁻¹*((K+1)/2)+64*δ*L^2*((K+1)/2)+8*M*R⁻¹*K+C6*K*M*(R^6)⁻¹
    (∑t:S→Fin 2,∫x:S→E,‖londonFermionTrial y W ζ x t‖^2 ∂Measure.pi (fun _:S=>μ))=1 ∧
    (∀t:S→Fin 2,londonGroupWeakH1 μ b (fun x:S→E=>(londonFermionTrial y W ζ x t).re) ∧
        londonGroupWeakH1 μ b (fun x:S→E=>(londonFermionTrial y W ζ x t).im)) ∧
    londonFermionPhysicalForm μ b y W ζ+(Fintype.card S:ℝ)/2≤
      (∑i:S,londonHydrogenShiftedForm μ (φ i))-(C6-ε-CErr)*W6:=by
  intro φ r W W6 CErr
  have hPair:∀p:LondonOrderedPair S,londonPairFirst p≠londonPairSecond p:=london_pair_index_ne
  have hDistinct:∀p q:LondonOrderedPair S,p≠q→({londonPairFirst p,londonPairSecond p}:Finset S)≠{londonPairFirst q,londonPairSecond q}:=london_pair_index_unique
  obtain ⟨hF,hBL,hSupp,hWD,hNorm⟩:=actual_london_correlated_spatial_gate μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout
    hχ'out hJ hJd s hs ψ hψ hL hRt L hLp (fun i=>by linarith [hLs i,hs i]) hSuppL hSuppR londonPairFirst londonPairSecond hPair hDistinct r
  have hsep:∀(i j:S),i≠j→(s i/10+s j/10≤‖y i-y j‖):=by
    intro i j hn
    have h1:s i≤‖y i-y j‖:=by simpa [norm_sub_rev] using hDist i j hn
    have h2:=hDist j i hn.symm
    linarith [hs i]
  have hn:=(actual_london_fermion_norm_isometry μ y (fun i=>s i/10) hsep W hSupp hF.1 ζ).2
  rw [hζ,hNorm,mul_one] at hn
  refine ⟨hn,?_,?_⟩
  · intro t
    obtain ⟨h1,h2,_,_⟩:=actual_london_fermion_complex_weak_H1 μ b y (fun i=>s i/10) W hBL hSupp hF.1 hWD hF.2.1 ζ t
    exact ⟨h1,h2⟩
  · have hPhys:=actual_london_fermion_full_physical_form μ b y s hs hDist W hF hSupp hWD ζ
    rw [hζ,hNorm,one_mul,mul_one] at hPhys
    have hUpper:=actual_london_within_group_upper μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hχ'in
      hJ hJd s hs y ψ hψ hL hRt hLp hK hLs hSuppL hSuppR hNormψ londonPairFirst londonPairSecond hPair hDistinct
      hR hM hδ hC hε (fun p=>hSep _ _ (hPair p)) (fun p=>hDist _ _ (hPair p))
      (fun p=>by simpa [norm_sub_rev] using hDist _ _ (hPair p).symm) hCard hβ hTail hNear
    change londonOneBodyForm μ b W+(∫x:S→E,(W x)^2*londonGroupNeutralPotential y londonPairFirst londonPairSecond x ∂Measure.pi (fun _:S=>μ))-
      (∑i:S,londonHydrogenShiftedForm μ (φ i))≤ -(C6-ε-CErr)*W6 at hUpper
    simp_rw [london_full_neutral_ordered_pairs] at hPhys
    linarith

#print axioms actual_london_one_group_fermionic_upper
end
end LondonLower
