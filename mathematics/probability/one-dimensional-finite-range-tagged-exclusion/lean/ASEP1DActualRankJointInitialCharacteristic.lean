import ASEP1DGenericWeightedScalarEndpoint
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem actualRank_jointInitialCharacteristic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS4:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃j:LineJumpL2 ρ hρ hρ1 S,
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let F:=fun t a=>(actualOrderRank S a t:ℝ)
    let σ:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2
    ∃N:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ,
      asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) μ N∧
      (∀t,MemLp (N t) 2 μ)∧(∀t,∫a,(N t a)^2∂μ=(t:ℝ)*σ)∧
      (∀s t:NNReal,s≤t→∫a,(N t a-N s a)^2∂μ=((t:ℝ)-(s:ℝ))*σ)∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(F T a-N T a)^2∂μ)) atTop (𝓝 0))∧
      (∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ)< |F t a-N t a|}) atTop (𝓝 0))∧
      ∀m:ℕ,∀k:ℕ→ℝ,∀w:ℕ→NNReal,(∀i,w i≤1)→
      ∀W:ℕ→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℂ,
      (∀n,@StronglyMeasurable _ ℂ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) (W n))→
      (∀n,∀ᵐa∂μ,‖W n a‖≤1)→
      let T:=fun i=>∑j∈Finset.range i,w j
      Tendsto (fun n:ℕ=>‖(∫a,W n a*asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range m,k i*(F (((n^2:ℕ):NNReal)*T (i+1)) a-F (((n^2:ℕ):NNReal)*T i) a)))∂μ)-
        (Real.exp (-(∑i∈Finset.range m,(w i:ℝ)*(k i)^2*σ)/2):ℂ)*(∫a,W n a∂μ)‖) atTop (𝓝 0):=by
  obtain ⟨j,F0,hJ,M,hJoint,hN,hNL,hM,hCad,hTerm,hFunc⟩:=actualRankFunctionalTerminalKV ρ hρ hρ1 S p hp δ hδ hS4 hP hS hsym L hL hZ hpos hm
  choose R hR hFR using fun n=>(F0 n).2.2.2
  have hR':∀n,0≤R n∧orderPhysicalSupport (R n) (F0 n).1:=fun n=>⟨hR n,hFR n⟩
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let N:=fun t a=>actualRankMartingale S p hp t a+M t a
  let F:=fun t a=>(actualOrderRank S a t:ℝ)
  let σ:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2
  have hLim:∀t,∃hG:MemLp (M t) 2 μ,Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F0 n) t) atTop (𝓝 (hG.toLp _)):=fun t=>⟨(hM t).choose,(hM t).choose_spec.1⟩
  obtain ⟨hN0,hE,hD⟩:=rankCompleted_terminalEnergy ρ hρ hρ1 S hS p hp hpos L (by omega) hZ j F0 R hR' hJ M hLim hN
  have hF:∀t,MemLp (F t) 2 μ:=actualRank_memLp S hS ρ hρ hρ1 p hp hpos
  have h0:∀ᵐa∂μ,F 0 a=N 0 a:=by
    filter_upwards [hN0,actualOrderRank_initial S ρ hρ hρ1 p hp] with a ha hb
    change (actualOrderRank S a 0:ℝ)=_
    change N 0 a=0 at ha
    rw [hb,ha];norm_num
  refine ⟨j,N,hN,hNL,hE,hD,hTerm,hFunc,?_⟩
  intro m k w hw W hWm hWn
  let T:=fun i=>∑j∈Finset.range i,w j
  let sel:=fun i:ℕ=>(⟨min i m,Nat.lt_succ_of_le (min_le_right i m)⟩:Fin (m+1))
  have hSel:∀i∈Finset.range m,(sel i).val=i:=by intro i hi;exact min_eq_left (Finset.mem_range.mp hi).le
  let k0:=fun i:Fin (m+1)=>k i.val
  let A:=1+∑i:Fin (m+1),|k0 i|
  have hA:1≤A:=by unfold A; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>abs_nonneg (k0 i))]
  have hk:∀i:Fin (m+1),|k0 i|≤A:=fun i=>(Finset.single_le_sum (fun j _=>abs_nonneg (k0 j)) (Finset.mem_univ i)).trans (by unfold A;linarith)
  have hmem:∀z:ℤ,(|z|=1∨|z|=2)→z∈S:=by
    intro z hz
    have hz':z∈({-2,-1,1,2}:Finset ℤ):=by
      simp
      rcases abs_choice z with he|he <;> rw [he] at hz <;> omega
    exact hS4 hz'
  have hlow:∀z:ℤ,(|z|=1∨|z|=2)→δ≤p z:=by
    intro z hz
    apply hP
    simp
    rcases abs_choice z with he|he <;> rw [he] at hz <;> omega
  have H:=rankCompleted_jointInitialCharacteristic ρ hρ hρ1 S hS hsym p hp hpos L hL hZ δ hδ hmem hlow F0 R hR' j hJ M hLim k0 A hA hk m sel w hw W hWm hWn
  dsimp only at H
  let Z:=fun (n:ℕ) i a=>(n:ℝ)⁻¹*F (((n^2:ℕ):NNReal)*T i) a
  let Y:=fun (n:ℕ) i a=>(n:ℝ)⁻¹*N (((n^2:ℕ):NNReal)*T i) a
  have hZL:∀n i,MemLp (Z n i) 2 μ:=fun n i=>(hF _).const_mul _
  have hYL:∀n i,MemLp (Y n i) 2 μ:=fun n i=>(hNL _).const_mul _
  have hZlim:∀i,Tendsto (fun n=>∫a,|Z n i a-Y n i a|∂μ) atTop (𝓝 0):=by
    intro i
    have He:=asepGenericScaledEndpointL1 μ F N hF hNL h0 hTerm (T i)
    simpa only [Z,Y,mul_sub] using He
  have H2:=genericWeightedScalarEndpointCharacteristic μ atTop Z Y hZL hYL hZlim W (fun n=>((hWm n).mono (asepFiniteRangeMarkedNaturalPastLE _ 0)).aestronglyMeasurable) hWn m k
  dsimp only at H2
  have hEq(n:ℕ)(a:_):(n:ℝ)⁻¹*(∑i∈Finset.range m,k0 (sel i)*(N (((n^2:ℕ):NNReal)*T (i+1)) a-N (((n^2:ℕ):NNReal)*T i) a))=∑i∈Finset.range m,k i*(Y n (i+1) a-Y n i a):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold k0 Y
    rw [hSel i hi]
    ring
  have hC:(∑i∈Finset.range m,(w i:ℝ)*(k0 (sel i))^2*σ)=(∑i∈Finset.range m,(w i:ℝ)*(k i)^2*σ):=by
    apply Finset.sum_congr rfl
    intro i hi
    unfold k0
    rw [hSel i hi]
  change Tendsto (fun n:ℕ=>‖(∫a,W n a*asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range m,k0 (sel i)*(N (((n^2:ℕ):NNReal)*T (i+1)) a-N (((n^2:ℕ):NNReal)*T i) a)))∂μ)-
    (Real.exp (-(∑i∈Finset.range m,(w i:ℝ)*(k0 (sel i))^2*σ)/2):ℂ)*(∫a,W n a∂μ)‖) atTop (𝓝 0) at H
  simp_rw [hEq,hC] at H
  have H3:=(tendsto_zero_iff_norm_tendsto_zero.mpr H2).add (tendsto_zero_iff_norm_tendsto_zero.mpr H)
  simp only [sub_add_sub_cancel,zero_add] at H3
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  convert H3 using 1
  funext n
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  dsimp only
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold Z
  ring
#print axioms actualRank_jointInitialCharacteristic
end
end ASEP1D
