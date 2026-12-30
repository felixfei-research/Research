import ASEP1DGenericWeightedCharacteristicDistance
import ASEP1DLineCompletedScaledIncrementAbs
import ASEPGenericDoubleLimitTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 9500000
theorem rankCompleted_jointInitialCharacteristic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hmem:∀z:ℤ,(|z|=1∨|z|=2)→z∈S) (hlow:∀z:ℤ,(|z|=1∨|z|=2)→δ≤p z)
    (F0:ℕ→LineCylinderSpace) (R0:ℕ→ℤ) (hR:∀n,0≤R0 n∧orderPhysicalSupport (R0 n) (F0 n).1)
    (u:LineJumpL2 ρ hρ hρ1 S)
    (hU:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F0 n)) atTop (𝓝 u))
    (E:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hLim:∀t,∃hG:MemLp (E t) 2 (pathLaw S ρ hρ hρ1 p hp),
      Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F0 n) t) atTop (𝓝 (hG.toLp _)))
    {I:Type*} (k:I→ℝ) (A:ℝ) (hA:1≤A) (hk:∀i,|k i|≤A)
    (b:ℕ) (sel:ℕ→I) (w:ℕ→NNReal) (hw:∀i,w i≤1)
    (W:ℕ→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℂ)
    (hWm:∀m,@StronglyMeasurable _ ℂ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) (W m))
    (hWn:∀m,∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,‖W m a‖≤1):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let M:=fun t a=>actualRankMartingale S p hp t a+E t a
    let T:=fun i=>∑j∈Finset.range i,w j
    let c:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+u‖^2
    Tendsto (fun n:ℕ=>‖(∫a,W n a*asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range b,k (sel i)*(M (((n^2:ℕ):NNReal)*T (i+1)) a-M (((n^2:ℕ):NNReal)*T i) a)))∂μ)-
      (Real.exp (-(∑i∈Finset.range b,(w i:ℝ)*(k (sel i))^2*c)/2):ℂ)*(∫a,W n a∂μ)‖) atTop (𝓝 0):=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let R:=actualRankMartingale S p hp
  let M:=fun t a=>R t a+E t a
  let C:=fun j=>actualRankCorrectedCylinderMartingale S ρ p hp (R0 j) (F0 j)
  let Z:=rankRawArrowVector ρ hρ hρ1 S p L hZ
  let G:=fun j=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F0 j)
  let T:=fun i=>∑j∈Finset.range i,w j
  let t:=fun n:ℕ=>((n^2:ℕ):NNReal)
  let F:=fun j (n:ℕ)=>∫a,W n a*asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range b,k (sel i)*(C j (t n*T (i+1)) a-C j (t n*T i) a)))∂μ
  let X:=fun (n:ℕ)=>∫a,W n a*asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range b,k (sel i)*(M (t n*T (i+1)) a-M (t n*T i) a)))∂μ
  let c:=fun j=>((Real.exp (-(∑i∈Finset.range b,(w i:ℝ)*(k (sel i))^2*‖Z+G j‖^2)/2)):ℂ)
  let c0:=((Real.exp (-(∑i∈Finset.range b,(w i:ℝ)*(k (sel i))^2*‖Z+u‖^2)/2)):ℂ)
  have hC:∀j,Tendsto (fun n=>F j n-c j*(∫a,W n a∂μ)) atTop (𝓝 0):=fun j=>tendsto_zero_iff_norm_tendsto_zero.mpr (rankCorrectedCylinder_jointInitialCharacteristic ρ hρ hρ1 S hS hsym p hp hpos (R0 j) L (hR j).1 hL hZ δ hδ hmem hlow (F0 j) (hR j).2 k A hA hk b sel w hw W hWm hWn)
  have hcS:Tendsto (fun j=>∑i∈Finset.range b,(w i:ℝ)*(k (sel i))^2*‖Z+G j‖^2) atTop (𝓝 (∑i∈Finset.range b,(w i:ℝ)*(k (sel i))^2*‖Z+u‖^2)):=tendsto_finset_sum _ fun i _=>((tendsto_const_nhds.add hU).norm.pow 2).const_mul _
  have hc:Tendsto c atTop (𝓝 c0):=Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp (hcS.neg.div_const 2))
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply asepGenericUniformApproximationLimit (fun j n=>F j n-c j*(∫a,W n a∂μ))
    (fun n=>X n-c0*(∫a,W n a∂μ)) (fun _=>0) 0 hC tendsto_const_nhds
  intro ε he
  let e:=ε/(2*((b+1:ℝ)*A))
  have hA0:0<A:=by linarith
  have he0:0<e:=div_pos he (by positivity)
  have hsmall:Tendsto (fun j=>4*(b:ℝ)*‖G j-u‖^2) atTop (𝓝 0):=by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hU).pow 2).const_mul (4*(b:ℝ))
  obtain ⟨j,hj,hj'⟩:=((tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually (eventually_lt_nhds (show 0<ε/2 by positivity))).and (hsmall.eventually (eventually_lt_nhds (sq_pos_of_pos he0))) |>.exists
  refine ⟨j,by simpa using he,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let Ej:=asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1)
  let d0:=fun i a=>(n:ℝ)⁻¹*((E (t n*T (i+1)) a-Ej (t n*T (i+1)) a)-(E (t n*T i) a-Ej (t n*T i) a))
  let d:=fun i a=>k (sel i)*d0 i a
  have htbound(i:ℕ)(hi:i≤b):(T i:ℝ)≤(b:ℝ):=by
    have H:T i≤(i:NNReal):=by
      unfold T
      calc
        _≤∑j∈Finset.range i,(1:NNReal):=Finset.sum_le_sum fun j _=>hw j
        _=_:=by simp
    exact_mod_cast H.trans (by exact_mod_cast hi)
  have hd0(i:ℕ)(hi:i∈Finset.range b):MemLp (d0 i) 2 μ∧(∫a,|d0 i a|∂μ)≤e:=
    lineCompleted_scaledIncrementAbs ρ hρ hρ1 S hS p hp hpos L (by omega) hZ F0 R0 hR u hU E hLim j n hn (T i) (T (i+1)) b (by positivity)
      (htbound i (Finset.mem_range.mp hi).le) (htbound (i+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) e he0 hj'.le
  have hd(i:ℕ)(hi:i∈Finset.range b):MemLp (d i) 2 μ∧(∫a,|d i a|∂μ)≤A*e:=by
    refine ⟨(hd0 i hi).1.const_mul _,?_⟩
    simp_rw [d,abs_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hd0 i hi).2 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (hk _) he0.le)
  have hdI(i:ℕ)(hi:i∈Finset.range b):Integrable (d i) μ:=((hd i hi).1.integrable (by norm_num))
  have hdsum:Integrable (fun a=>|∑i∈Finset.range b,d i a|) μ:=(integrable_finset_sum _ hdI).abs
  have hM2(v:NNReal):MemLp (M v) 2 μ:=(actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos v).add (hLim v).choose
  have hC2(v:NNReal):MemLp (C j v) 2 μ:=actualRankCorrectedCylinderMartingale_memLp S hS ρ hρ hρ1 p hp hpos (R0 j) (F0 j) v
  let f:=fun a=>(n:ℝ)⁻¹*(∑i∈Finset.range b,k (sel i)*(M (t n*T (i+1)) a-M (t n*T i) a))
  let g0:=fun a=>(n:ℝ)⁻¹*(∑i∈Finset.range b,k (sel i)*(C j (t n*T (i+1)) a-C j (t n*T i) a))
  have hf:Integrable f μ:=(integrable_finset_sum _ fun i _=>(((hM2 _).sub (hM2 _)).const_mul _).integrable (by norm_num)).const_mul _
  have hg0:Integrable g0 μ:=(integrable_finset_sum _ fun i _=>(((hC2 _).sub (hC2 _)).const_mul _).integrable (by norm_num)).const_mul _
  have hEq:∀a,f a-g0 a=∑i∈Finset.range b,d i a:=by
    intro a;unfold f g0
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold d d0 M C R Ej actualRankCorrectedCylinderMartingale
    ring
  have H:=genericWeightedCharacteristicDistance μ f g0 (W n) ((hWm n).mono (asepFiniteRangeMarkedNaturalPastLE _ 0)).aestronglyMeasurable (hWn n) hf.aestronglyMeasurable hg0.aestronglyMeasurable (by simp_rw [hEq];exact hdsum)
  simp_rw [hEq] at H
  have hPhase:‖X n-F j n‖≤ε/2:=by
    calc
      _≤∫a,|∑i∈Finset.range b,d i a|∂μ:=H
      _≤∫a,∑i∈Finset.range b,|d i a|∂μ:=integral_mono hdsum (integrable_finset_sum _ fun i hi=>(hdI i hi).abs) fun a=>abs_sum_le_sum_abs _ _
      _=∑i∈Finset.range b,∫a,|d i a|∂μ:=integral_finset_sum _ fun i hi=>(hdI i hi).abs
      _≤∑i∈Finset.range b,A*e:=Finset.sum_le_sum fun i hi=>(hd i hi).2
      _=(b:ℝ)*(A*e):=by simp [nsmul_eq_mul]
      _≤ε/2:=by unfold e;field_simp; nlinarith
  have hWI:=genericBoundedComplexIntegral μ (W n) (hWn n)
  have hCdiff:‖(c j-c0)*(∫a,W n a∂μ)‖≤ε/2:=by
    rw [norm_mul]
    exact (mul_le_mul hj.le hWI (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have heq:(X n-c0*(∫a,W n a∂μ))-(F j n-c j*(∫a,W n a∂μ))=(X n-F j n)+(c j-c0)*(∫a,W n a∂μ):=by ring
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith)
#print axioms rankCompleted_jointInitialCharacteristic
end
end ASEP1D
