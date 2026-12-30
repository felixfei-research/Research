import ASEP1DActualRankInitialProxyCharacteristic
import ASEP1DActualInitialRayCharacteristic
import ASEP1DActualRankJointInitialCharacteristicGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualRankInitialProxy_jointCharacteristic_martingaleData (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0) (a:ℝ):
    ∃σ:ℝ,0≤σ∧
    let μ:=pathLaw S ρ hρ hρ1 p hp
    ∃N:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ,
    asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) μ N∧
    (∀t,MemLp (N t) 2 μ)∧(∀ᵐω∂μ,N 0 ω=0)∧
    (∀t,∫ω,(N t ω)^2∂μ=(t:ℝ)*σ)∧
    (∀s t:NNReal,s≤t→∫ω,(N t ω-N s ω)^2∂μ=((t:ℝ)-(s:ℝ))*σ)∧
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,((actualOrderRank S ω T:ℝ)-N T ω)^2∂μ)) atTop (𝓝 0)∧
    ∀M:ℕ,∀k:ℕ→ℝ,∀w:ℕ→NNReal,(∀i,w i≤1)→
      let T:=fun i=>∑j∈Finset.range i,w j
      Tendsto (fun n:ℕ=>∫ω,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*
        (actualRankInitialProxy S ρ a ω (((n^2:ℕ):NNReal)*T (i+1))-actualRankInitialProxy S ρ a ω (((n^2:ℕ):NNReal)*T i))))∂pathLaw S ρ hρ hρ1 p hp)
      atTop (𝓝 (Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*(σ+ρ*(1-ρ)*|a|))/2):ℂ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  by_cases hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b
  · have hControl:=rankControlAll_exists S p hp hS hgen hdiv L (by omega) hZ 1 (by norm_num)
    have hPerm:=rankPermutationControl_exists ρ hρ hρ1 S hS p hp hpos L (by omega) hZ hgen hdiv
    obtain ⟨j,N,hN,hNL,hE,hD,hTerm,hFunc,hChar⟩:=actualRank_jointInitialCharacteristic_general ρ hρ hρ1 S p hp 1 (by norm_num) hControl hS hsym L hL hZ hPerm hpos hm
    let σ:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2
    have hN0:∀ᵐω∂μ,N 0 ω=0:=by
      have hSq:(∫ω,(N 0 ω)^2∂μ)=0:=by simpa using hE 0
      have H:∀ᵐω∂μ,(N 0 ω)^2=0:=(integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) ((memLp_two_iff_integrable_sq (hNL 0).aestronglyMeasurable).mp (hNL 0))).mp hSq
      exact H.mono fun ω h=>by nlinarith
    refine ⟨σ,sq_nonneg _,N,hN,hNL,hN0,hE,hD,hTerm,?_⟩
    intro M k w hw T
    have hT:Monotone T:=by
      apply monotone_nat_of_le_succ
      intro i
      unfold T
      rw [Finset.sum_range_succ]
      exact le_self_add
    let W:=actualInitialRayPhase S ρ a M k T
    have H:=hChar M k w hw W (actualInitialRayPhase_adapted S ρ a M k T) (fun n=>Eventually.of_forall fun ω=>(actualInitialRayPhase_norm S ρ a M k T n ω).le)
    have hInit:=actualInitialRayPhase_limit S hS ρ hρ hρ1 p hp a M k T hT
    have hG:=hInit.const_mul ((Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*σ)/2):ℂ))
    have hDiff:=tendsto_zero_iff_norm_tendsto_zero.mpr H
    have H2:=hDiff.add hG
    have hTime(i:ℕ):((T (i+1):NNReal):ℝ)-(T i:ℝ)=(w i:ℝ):=by
      unfold T;rw [Finset.sum_range_succ,NNReal.coe_add];ring
    have hExp:(Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*σ)/2):ℂ)*
      (Real.exp (-(ρ*(1-ρ)/2)*(∑i∈Finset.range M,|a| *((T (i+1):ℝ)-(T i:ℝ))*(k i)^2)):ℂ)=
      (Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*(σ+ρ*(1-ρ)*|a|))/2):ℂ):=by
      rw [←Complex.ofReal_mul,←Real.exp_add]
      congr 2
      simp_rw [hTime]
      rw [←Finset.sum_neg_distrib,Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_neg_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hEq(n:ℕ)(ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
      W n ω*asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*((actualOrderRank S ω (((n^2:ℕ):NNReal)*T (i+1)):ℝ)-(actualOrderRank S ω (((n^2:ℕ):NNReal)*T i):ℝ))))=
      asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*(actualRankInitialProxy S ρ a ω (((n^2:ℕ):NNReal)*T (i+1))-actualRankInitialProxy S ρ a ω (((n^2:ℕ):NNReal)*T i)))):=by
      unfold W actualInitialRayPhase initialRayPhaseInput actualRankInitialProxy
      rw [←asepCharacteristicPhaseAdd]
      congr 1
      rw [←mul_add,←Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
    change Tendsto (fun n:ℕ=>(∫ω,W n ω*asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*((actualOrderRank S ω (((n^2:ℕ):NNReal)*T (i+1)):ℝ)-(actualOrderRank S ω (((n^2:ℕ):NNReal)*T i):ℝ))))∂μ)-
      (Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*σ)/2):ℂ)*(∫ω,W n ω∂μ)+
      (Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*σ)/2):ℂ)*(∫ω,W n ω∂μ)) atTop
      (𝓝 (0+(Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*σ)/2):ℂ)*(Real.exp (-(ρ*(1-ρ)/2)*(∑i∈Finset.range M,|a| *((T (i+1):ℝ)-(T i:ℝ))*(k i)^2)):ℂ))) at H2
    simpa only [sub_add_cancel,zero_add,hEq,hExp] using H2
  · have hNear:=generating_singleLength_nearest S p hS hgen hdiv
    have hZero:=nearest_rankZeroAllAE S hS ρ hρ hρ1 p hp hpos hNear
    let N:=fun (_:NNReal) (_:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))=>(0:ℝ)
    have hTerm:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,((actualOrderRank S ω T:ℝ)-N T ω)^2∂μ)) atTop (𝓝 0):=by
      have he(T:NNReal):(∫ω,((actualOrderRank S ω T:ℝ)-N T ω)^2∂μ)=0:=by
        rw [←integral_zero]
        apply integral_congr_ae
        filter_upwards [hZero] with ω hw
        simp [N,hw]
      simp_rw [he,mul_zero]
      exact tendsto_const_nhds
    refine ⟨0,le_rfl,N,asepFiniteRangeMarkedNaturalMartingaleZero _ _,fun _=>memLp_const _,Eventually.of_forall fun _=>rfl,?_,?_,hTerm,?_⟩
    · intro t;simp [N]
    · intro s t h;simp [N]
    intro M k w hw T
    have hT:Monotone T:=by apply monotone_nat_of_le_succ;intro i;unfold T;rw [Finset.sum_range_succ];exact le_self_add
    have hTime(i:ℕ):((T (i+1):NNReal):ℝ)-(T i:ℝ)=(w i:ℝ):=by unfold T;rw [Finset.sum_range_succ,NNReal.coe_add];ring
    have hInit:=actualInitialRayPhase_limit S hS ρ hρ hρ1 p hp a M k T hT
    have hEq(n:ℕ):(∫ω,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*(actualRankInitialProxy S ρ a ω (((n^2:ℕ):NNReal)*T (i+1))-actualRankInitialProxy S ρ a ω (((n^2:ℕ):NNReal)*T i))))∂μ)=
      ∫ω,actualInitialRayPhase S ρ a M k T n ω∂μ:=by
      apply integral_congr_ae
      filter_upwards [hZero] with ω hω
      unfold actualRankInitialProxy actualInitialRayPhase initialRayPhaseInput
      simp_rw [hω,Int.cast_zero,zero_add]
    change Tendsto (fun n:ℕ=>∫ω,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range M,k i*(actualRankInitialProxy S ρ a ω (((n^2:ℕ):NNReal)*T (i+1))-actualRankInitialProxy S ρ a ω (((n^2:ℕ):NNReal)*T i))))∂μ) atTop _
    simp_rw [hEq]
    convert hInit using 1
    congr 3
    simp_rw [hTime,zero_add]
    rw [←Finset.sum_neg_distrib,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
#print axioms actualRankInitialProxy_jointCharacteristic_martingaleData
end
end ASEP1D
