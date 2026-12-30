import ASEP1DGenericScalarEndpointCharacteristic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem actualRank_jointCharacteristicReal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
      let T:=fun i=>∑j∈Finset.range i,w j
      Tendsto (fun n:ℝ=>∫a,asepCharacteristicPhase (n⁻¹*(∑i∈Finset.range m,k i*(F ((n^2).toNNReal*T (i+1)) a-F ((n^2).toNNReal*T i) a)))∂μ) atTop
        (𝓝 (Real.exp (-(∑i∈Finset.range m,(w i:ℝ)*(k i)^2*σ)/2):ℂ)):=by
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
  intro m k w hw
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
  have H:=rankCompleted_jointCharacteristic ρ hρ hρ1 S hS hsym p hp hpos L hL hZ δ hδ hmem hlow F0 R hR' j hJ M hLim k0 A hA hk m sel w hw
  dsimp only at H
  let Z:=fun (n:ℕ) i a=>(n:ℝ)⁻¹*F (((n^2:ℕ):NNReal)*T i) a
  let Y:=fun (n:ℕ) i a=>(n:ℝ)⁻¹*N (((n^2:ℕ):NNReal)*T i) a
  have hZL:∀n i,MemLp (Z n i) 2 μ:=fun n i=>(hF _).const_mul _
  have hYL:∀n i,MemLp (Y n i) 2 μ:=fun n i=>(hNL _).const_mul _
  have hZlim:∀i,Tendsto (fun n=>∫a,|Z n i a-Y n i a|∂μ) atTop (𝓝 0):=by
    intro i
    have He:=asepGenericScaledEndpointL1 μ F N hF hNL h0 hTerm (T i)
    simpa only [Z,Y,mul_sub] using He
  have H2:=genericScalarEndpointCharacteristic μ atTop Z Y hZL hYL hZlim m k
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
  change Tendsto (fun n:ℕ=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range m,k0 (sel i)*(N (((n^2:ℕ):NNReal)*T (i+1)) a-N (((n^2:ℕ):NNReal)*T i) a)))∂μ) atTop (𝓝 (Real.exp (-(∑i∈Finset.range m,(w i:ℝ)*(k0 (sel i))^2*σ)/2):ℂ)) at H
  simp_rw [hEq,hC] at H
  have H3:=(tendsto_zero_iff_norm_tendsto_zero.mpr H2).add H
  simp only [sub_add_cancel,zero_add] at H3
  let Zr:=fun (n:ℝ) i a=>n⁻¹*F ((n^2).toNNReal*T i) a
  let Zf:=fun (n:ℝ) i a=>Z ⌊n⌋₊ i a
  have hZr:∀n i,MemLp (Zr n i) 2 μ:=fun n i=>(hF _).const_mul _
  have hZf:∀n i,MemLp (Zf n i) 2 μ:=fun n i=>hZL _ _
  have hRlim:∀i,Tendsto (fun n:ℝ=>∫a,|Zr n i a-Zf n i a|∂μ) atTop (𝓝 0):=fun i=>asepGenericRealScalePhysicalEndpoint μ F N hF hNL h0 hTerm σ (by positivity) hE hD (T i)
  have H4:=genericScalarEndpointCharacteristic μ atTop Zr Zf hZr hZf hRlim m k
  have H5:=(tendsto_zero_iff_norm_tendsto_zero.mpr H4).add (H3.comp (tendsto_nat_floor_atTop (α:=ℝ)))
  simp only [Function.comp_def,Zf,sub_add_cancel,zero_add] at H5
  convert H5 using 1
  funext n
  congr 1
  funext a
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold Zr
  ring
#print axioms actualRank_jointCharacteristicReal
end
end ASEP1D
