import ASEPFiniteRangeMarkedCompletedScaledIncrementAbs
import ASEPGenericDoubleLimitTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000

theorem asepFiniteRangeMarkedCompletedJointCharacteristic {I:Type*} [Fintype I] (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:I→{z:Site // z∈D}→ℝ)
    (V:I→ℕ→Finset Site) (g:I→ℕ→Finset Site→ℂ) (hg:∀i n B,¬B⊆V i n→g i n B=0)
    (hR:∀i n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V i n) (g i n) η).im=0)
    (u:I→ASEPFiniteRangeArrowL2 D)
    (hU:∀i,Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V i n) (g i n) (hg i n))) atTop (𝓝 (u i)))
    (E:I→NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ)
    (hL:∀i t,∃hG:MemLp (E i t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V i n) (g i n) t) atTop (𝓝 (hG.toLp _)))
    (b:ℕ) (sel:ℕ→I) (w:ℕ→NNReal) (hw:∀i,w i≤1):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=fun i t a=>asepFiniteRangeMarkedWeightedRawMartingale D p (k i) t a+E i t a
    let T:=fun i=>∑j∈Finset.range i,w j
    let c:=fun i=>‖asepFiniteRangeWeightedRawTagArrowField ρ D p (k i)+u i‖^2
    Tendsto (fun n:ℕ=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range b,
      (M (sel i) (((n^2:ℕ):NNReal)*T (i+1)) a-M (sel i) (((n^2:ℕ):NNReal)*T i) a))) ∂μ) atTop
      (𝓝 (Real.exp (-(∑i∈Finset.range b,(w i:ℝ)*c (sel i))/2):ℂ)):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let R:=fun i=>asepFiniteRangeMarkedWeightedRawMartingale D p (k i)
  let M:=fun i t a=>R i t a+E i t a
  let C:=fun j i=>asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p (k i) (V i j) (g i j)
  let A:=fun i=>asepFiniteRangeWeightedRawTagArrowField ρ D p (k i)
  let G:=fun i j=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V i j) (g i j) (hg i j))
  let T:=fun i=>∑j∈Finset.range i,w j
  let t:=fun n:ℕ=>((n^2:ℕ):NNReal)
  let F:=fun j (n:ℕ)=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range b,(C j (sel i) (t n*T (i+1)) a-C j (sel i) (t n*T i) a))) ∂μ
  let X:=fun (n:ℕ)=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range b,(M (sel i) (t n*T (i+1)) a-M (sel i) (t n*T i) a))) ∂μ
  let c:=fun j=>((Real.exp (-(∑i∈Finset.range b,(w i:ℝ)*‖A (sel i)+G (sel i) j‖^2)/2)):ℂ)
  let c0:=((Real.exp (-(∑i∈Finset.range b,(w i:ℝ)*‖A (sel i)+u (sel i)‖^2)/2)):ℂ)
  have hC:∀j,Tendsto (F j) atTop (𝓝 (c j)):=fun j=>asepFiniteRangeMarkedCylinderJointCharacteristic D hD ρ hρ hρ1 p hp hpos k
    (fun i=>V i j) (fun i=>g i j) (fun i=>hg i j) (fun i=>hR i j) b sel w hw
  have hcS:Tendsto (fun j=>∑i∈Finset.range b,(w i:ℝ)*‖A (sel i)+G (sel i) j‖^2) atTop
      (𝓝 (∑i∈Finset.range b,(w i:ℝ)*‖A (sel i)+u (sel i)‖^2)):=tendsto_finset_sum _ fun i _=>((tendsto_const_nhds.add (hU (sel i))).norm.pow 2).const_mul _
  have hc:Tendsto c atTop (𝓝 c0):=Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp (hcS.neg.div_const 2))
  apply asepGenericUniformApproximationLimit F X c c0 hC hc
  intro ε he
  let e:=ε/(b+1:ℝ)
  have he0:0<e:=div_pos he (by positivity)
  have hsmall:∀ᶠj in atTop,∀i:I,4*(b:ℝ)*‖G i j-u i‖^2≤e^2:=by
    rw [eventually_all]
    intro i
    have H:Tendsto (fun j=>4*(b:ℝ)*‖G i j-u i‖^2) atTop (𝓝 0):=by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hU i)).pow 2).const_mul (4*(b:ℝ))
    exact (H.eventually (eventually_lt_nhds (sq_pos_of_pos he0))).mono fun _ h=>h.le
  obtain ⟨j,hj,hj'⟩:=((tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually (eventually_lt_nhds he)).and hsmall |>.exists
  refine ⟨j,hj,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let δ:=fun i a=>(n:ℝ)⁻¹*((E (sel i) (t n*T (i+1)) a-asepFiniteRangeMarkedEnvMartingale D ρ p (V (sel i) j) (g (sel i) j) (t n*T (i+1)) a)-
    (E (sel i) (t n*T i) a-asepFiniteRangeMarkedEnvMartingale D ρ p (V (sel i) j) (g (sel i) j) (t n*T i) a))
  have htbound(i:ℕ)(hi:i≤b):(T i:ℝ)≤(b:ℝ):=by
    have H:T i≤(i:NNReal):=by
      unfold T
      calc
        _≤∑j∈Finset.range i,(1:NNReal):=Finset.sum_le_sum fun j _=>hw j
        _=_:=by simp
    exact_mod_cast H.trans (by exact_mod_cast hi)
  have hδ(i:ℕ)(hi:i∈Finset.range b):MemLp (δ i) 2 μ∧(∫a,|δ i a| ∂μ)≤e:=
    asepFiniteRangeMarkedCompletedScaledIncrementAbs D hD ρ hρ hρ1 p hp hpos (V (sel i)) (g (sel i)) (hg (sel i)) (hR (sel i)) (u (sel i)) (hU (sel i)) (E (sel i)) (hL (sel i)) j n hn (T i) (T (i+1)) b (by positivity)
      (htbound i (Finset.mem_range.mp hi).le) (htbound (i+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) e he0 (hj' (sel i))
  have hδI(i:ℕ)(hi:i∈Finset.range b):Integrable (δ i) μ:=((hδ i hi).1.integrable (by norm_num))
  have hδsum:Integrable (fun a=>|∑i∈Finset.range b,δ i a|) μ:=(integrable_finset_sum _ hδI).abs
  have hM2(i:I)(v:NNReal):MemLp (M i v) 2 μ:=(asepFiniteRangeMarkedWeightedRawMartingaleL2 D ρ hρ hρ1 p hp hpos (k i) v).add (hL i v).choose
  have hC2(i:I)(v:NNReal):MemLp (C j i v) 2 μ:=asepFiniteRangeMarkedWeightedCorrectedCylinderL2 D ρ hρ hρ1 p hp hpos (k i) (V i j) (g i j) v
  let f:=fun a=>(n:ℝ)⁻¹*(∑i∈Finset.range b,(M (sel i) (t n*T (i+1)) a-M (sel i) (t n*T i) a))
  let g0:=fun a=>(n:ℝ)⁻¹*(∑i∈Finset.range b,(C j (sel i) (t n*T (i+1)) a-C j (sel i) (t n*T i) a))
  have hf:Integrable f μ:=(integrable_finset_sum _ fun i _=>((hM2 (sel i) _).sub (hM2 (sel i) _)).integrable (by norm_num)).const_mul _
  have hg0:Integrable g0 μ:=(integrable_finset_sum _ fun i _=>((hC2 (sel i) _).sub (hC2 (sel i) _)).integrable (by norm_num)).const_mul _
  have hEq:∀a,f a-g0 a=∑i∈Finset.range b,δ i a:=by
    intro a;unfold f g0
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold δ M C R asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale
    ring
  have H:=asepGenericCharacteristicIntegralDistance μ f g0 hf.aestronglyMeasurable hg0.aestronglyMeasurable (by simp_rw [hEq];exact hδsum)
  simp_rw [hEq] at H
  change ‖X n-F j n‖≤_
  calc
    _≤∫a,|∑i∈Finset.range b,δ i a| ∂μ:=H
    _≤∫a,∑i∈Finset.range b,|δ i a| ∂μ:=integral_mono hδsum (integrable_finset_sum _ fun i hi=>(hδI i hi).abs) fun a=>abs_sum_le_sum_abs _ _
    _=∑i∈Finset.range b,∫a,|δ i a| ∂μ:=integral_finset_sum _ fun i hi=>(hδI i hi).abs
    _≤∑i∈Finset.range b,e:=Finset.sum_le_sum fun i hi=>(hδ i hi).2
    _=(b:ℝ)*e:=by simp [nsmul_eq_mul]
    _≤ε:=by unfold e;field_simp;linarith

#print axioms asepFiniteRangeMarkedCompletedJointCharacteristic
end
end ASEPTwoPin
