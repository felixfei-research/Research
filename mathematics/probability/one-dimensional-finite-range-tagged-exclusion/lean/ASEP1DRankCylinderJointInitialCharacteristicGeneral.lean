import ASEP1DRankCylinderJointInitialCharacteristic
import ASEP1DRankCompletedJointCharacteristicGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankCorrectedCylinder_jointInitialCharacteristic_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hPerm:RankPermutationControl ρ hρ hρ1 S hS p L hZ)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1)
    {I:Type*} (k:I→ℝ) (A:ℝ) (hA:1≤A) (hk:∀i,|k i|≤A)
    (b:ℕ) (sel:ℕ→I) (w:ℕ→NNReal) (hw:∀i,w i≤1)
    (W:ℕ→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℂ)
    (hWm:∀m,@StronglyMeasurable _ ℂ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) (W m))
    (hWn:∀m,∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,‖W m a‖≤1):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
    let c:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2
    let T:=fun i=>∑j∈Finset.range i,w j
    Tendsto (fun n:ℕ=>‖(∫a,W n a*asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range b,k (sel i)*(M (((n^2:ℕ):NNReal)*T (i+1)) a-M (((n^2:ℕ):NNReal)*T i) a)))∂μ)-
      (Real.exp (-(∑i∈Finset.range b,(w i:ℝ)*(k (sel i))^2*c)/2):ℂ)*(∫a,W n a∂μ)‖) atTop (𝓝 0):=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let D:=embeddedSupport S
  let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
  let G:=rankCorrectedLineCylinder S hS p hp R L hR (by omega) hZ F hF
  let B:=markedLineCylinderAdaptedIntegral S G
  let c:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2
  let M' :=fun (i:I) t a=>k i*M t a
  let B' :=fun (i:I) t a=>(k i)^2*B t a
  have hM:=actualRankCorrectedCylinderMartingale_natural S hS ρ hρ hρ1 p hp hpos R F
  have hM':∀i,asepFiniteRangeMarkedNaturalMartingaleProperty D μ (M' i):=by
    intro i
    refine ⟨fun t=>stronglyMeasurable_const.mul (hM.1 t),fun t=>(hM.2.1 t).const_mul _,?_⟩
    intro s t hst V hV
    unfold M'
    rw [integral_const_mul,integral_const_mul,hM.2.2 s t hst V hV]
  have hL2:∀i t,MemLp (M' i t) 2 μ:=fun i t=>(actualRankCorrectedCylinderMartingale_memLp S hS ρ hρ hρ1 p hp hpos R F t).const_mul _
  have hBx:∀i t,@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast D t) (B' i t):=fun i t=>stronglyMeasurable_const.mul (markedLineCylinderAdaptedIntegral_adapted S G t)
  have hBi(t:NNReal):Integrable (B t) μ:=by
    apply (lineCylinderInterval_integrable true S ρ hρ hρ1 p hp G 0 t (zero_le _)).congr
    filter_upwards [markedLineCylinderAdaptedIntegral_exactAllAE S ρ hρ hρ1 p hp G] with a ha
    exact (ha t).symm
  have hB':∀i t,Integrable (B' i t) μ:=fun i t=>(hBi t).const_mul _
  obtain ⟨C,hC,hMom⟩:=rankCorrectedCylinder_unitMoments ρ hρ hρ1 S hS p hp hpos R L hR (by omega) hZ F hF
  obtain ⟨Cbr,hCbr,hBound⟩:=rankCorrectedCylinder_incrementBracket ρ hρ hρ1 S hS p hp R L hR (by omega) hZ F hF
  have hMom':∀(i:I) (u v:NNReal),u≤v→v-u≤1→∀r:ℕ,r≤4→Integrable (fun a=>|M' i v a-M' i u a|^r) μ∧(∫a,|M' i v a-M' i u a|^r∂μ)≤A^4*C:=by
    intro i u v huv hunit r hr
    have H:=hMom u v huv hunit r hr
    dsimp only at H
    have he:∀a,|M' i v a-M' i u a|^r=|k i|^r*|M v a-M u a|^r:=by intro a;unfold M';rw [←mul_sub,abs_mul,mul_pow]
    simp_rw [he]
    refine ⟨H.1.const_mul _,?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left H.2 (by positivity)).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) (hk i) r).trans (pow_le_pow_right₀ hA hr)) hC)
  have hBound':∀i,∀ᵐa∂μ,∀u v:NNReal,u≤v→0≤B' i v a-B' i u a∧B' i v a-B' i u a≤A^2*Cbr*((v:ℝ)-(u:ℝ)):=by
    intro i
    filter_upwards [hBound] with a ha
    intro u v huv
    have H:=ha u v huv
    dsimp only at H
    change 0≤B' i v a-B' i u a∧_
    unfold B'
    rw [←mul_sub]
    refine ⟨mul_nonneg (sq_nonneg _) H.1,?_⟩
    have hK:(k i)^2≤A^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
    have H3:=mul_le_mul hK H.2 H.1 (by positivity)
    nlinarith [H3]
  have hCancel':∀i u v,u≤v→∀V:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D u) V→(∫a in V,(M' i v a-M' i u a)^2-(B' i v a-B' i u a)∂μ)=0:=by
    intro i u v huv V hV
    have H:=rankCorrectedCylinder_incrementCancellation ρ hρ hρ1 S hS p hp hpos R L hR (by omega) hZ F hF u v huv V hV
    dsimp only at H
    have he:∀a,(M' i v a-M' i u a)^2-(B' i v a-B' i u a)=(k i)^2*((M v a-M u a)^2-(B v a-B u a)):=by intro a;unfold M' B';ring
    simp_rw [he]
    rw [integral_const_mul,H,mul_zero]
  have hB0:∀ᵐa∂μ,B 0 a=0:=(actualRankCorrectedCylinderBracket_path S hS ρ hρ hρ1 p hp R L hR (by omega) hZ F hF).mono fun a ha=>ha.1
  have hLLN:=rankCorrectedCylinder_bracketL1LLN_general ρ hρ hρ1 S hS hsym p hp hpos R L hR hL hZ hPerm F hF
  have hMean:c=∫η,G.1 η∂palmMeasure ρ hρ hρ1:=rankCorrectedArrowVector_normSq ρ hρ hρ1 S hS p hp L R (by omega) hR hZ F hF
  have hLLN':∀i,Tendsto (fun T:NNReal=>∫a,|(T:ℝ)⁻¹*B' i T a-(k i)^2*c|∂μ) atTop (𝓝 0):=by
    intro i
    have he:∀(T:NNReal) a, (T:ℝ)⁻¹*B' i T a-(k i)^2*c=(k i)^2*((T:ℝ)⁻¹*B T a-∫η,G.1 η∂palmMeasure ρ hρ hρ1):=by intro T a;unfold B';rw [hMean];ring
    simp_rw [he,abs_mul,abs_of_nonneg (sq_nonneg (k i)),integral_const_mul]
    simpa using hLLN.const_mul ((k i)^2)
  have H:=genericMarked_blockInitialCharacteristic D μ M' B' hM' hL2 hBx hB' (A^4*C) (A^2*Cbr) (by positivity) (by positivity) hMom' hBound' hCancel'
    (fun i=>(k i)^2*c) (fun i=>hB0.mono fun a ha=>by unfold B';rw [ha,mul_zero]) hLLN' b sel w hw W hWm hWn
  have he(n:ℕ)(a:_):(∑i∈Finset.range b,(M' (sel i) (((n^2:ℕ):NNReal)*(∑j∈Finset.range (i+1),w j)) a-M' (sel i) (((n^2:ℕ):NNReal)*(∑j∈Finset.range i,w j)) a))=
      ∑i∈Finset.range b,k (sel i)*(M (((n^2:ℕ):NNReal)*(∑j∈Finset.range (i+1),w j)) a-M (((n^2:ℕ):NNReal)*(∑j∈Finset.range i,w j)) a):=by
    apply Finset.sum_congr rfl
    intro i hi
    unfold M'
    ring
  have he2:(∑i∈Finset.range b,(w i:ℝ)*((k (sel i))^2*c))=(∑i∈Finset.range b,(w i:ℝ)*(k (sel i))^2*c):=by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  dsimp only at H
  simp_rw [he,he2] at H
  exact H
#print axioms rankCorrectedCylinder_jointInitialCharacteristic_general
end
end ASEP1D
