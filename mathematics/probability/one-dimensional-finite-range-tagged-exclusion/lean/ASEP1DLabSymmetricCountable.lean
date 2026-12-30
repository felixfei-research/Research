import ASEP1DLabResidualMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labSymmetric_countableMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (T:NNReal) (ε:ℝ) (hε:0<ε) (times:ℕ→{t:NNReal//t≤T}):
    (labMixtureLaw S ρ hρ hρ1 p hp) {a|∃n:ℕ,ε < |(labTrajectoryIntegral 0 (times n).1 (labEnvGenerator S p R L F) a+labTrajectoryIntegral 0 (times n).1 (labEnvGenerator S (reversedLineRate p) R L F) a)/2|}≤
      ENNReal.ofReal (12*(T:ℝ)*(∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1)/ε^2):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let M:=fun t=>labForwardResidual S p R L F 0 t
  let N:=fun t=>labBackwardResidual S p R L F t T
  let z:{t:NNReal//t≤T}:=⟨0,zero_le _⟩
  let A:={a:LabTrajectory|∃n:ℕ,ε/2 < |M (times n).1 a|}
  let B:={a:LabTrajectory|∃n:ℕ,ε/2 < |N (times n).1 a|}
  let D:={a:LabTrajectory|ε/2 < |N 0 a|}
  have hAdd:∀ᵐa∂μ,∀n:ℕ,labBackwardResidual S p R L F 0 (times n).1 a+N (times n).1 a=N 0 a:=by
    rw [ae_all_iff]
    intro n
    exact labBackwardResidual_addAE S hS ρ hρ hρ1 p hp 0 (times n).1 T (zero_le _) (times n).2 R L hR (by omega) hZ F hF hM C hC
  have hInc:∀ᵐa∂μ,(∃n:ℕ,ε < |(labTrajectoryIntegral 0 (times n).1 (labEnvGenerator S p R L F) a+labTrajectoryIntegral 0 (times n).1 (labEnvGenerator S (reversedLineRate p) R L F) a)/2|)→a∈A∪B∪D:=by
    filter_upwards [hAdd] with a ha h
    obtain ⟨n,hn⟩:=h
    by_contra hh
    have hA:|M (times n).1 a|≤ε/2:=le_of_not_gt (fun h=>hh (Or.inl (Or.inl ⟨n,h⟩)))
    have hB:|N (times n).1 a|≤ε/2:=le_of_not_gt (fun h=>hh (Or.inl (Or.inr ⟨n,h⟩)))
    have hD:|N 0 a|≤ε/2:=le_of_not_gt (fun h=>hh (Or.inr h))
    have hSum:=labResidual_sum S p R L F 0 (times n).1 a
    have hE:labBackwardResidual S p R L F 0 (times n).1 a=N 0 a-N (times n).1 a:=by linarith [ha n]
    rw [hE] at hSum
    change M (times n).1 a+(N 0 a-N (times n).1 a)=-_ at hSum
    have hV:|M (times n).1 a+(N 0 a-N (times n).1 a)|≤ε/2+(ε/2+ε/2):=(abs_add_le _ _).trans (add_le_add hA ((abs_sub _ _).trans (add_le_add hD hB)))
    rw [hSum,abs_neg] at hV
    rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at hn
    linarith
  let K:=((T:ℝ)*(∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1)/(ε/2)^2)
  have hA:μ A≤ENNReal.ofReal K:=labForward_countableMaximal S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC T (ε/2) (by positivity) times
  have hB:μ B≤ENNReal.ofReal K:=labBackward_countableMaximal S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC T (ε/2) (by positivity) times
  have hD:μ D≤ENNReal.ofReal K:=by
    apply (measure_mono (show D⊆{a|∃n:ℕ,ε/2 < |N ((fun _=>z) n).1 a|} from fun a ha=>⟨0,ha⟩)).trans
    exact labBackward_countableMaximal S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC T (ε/2) (by positivity) (fun _=>z)
  have hK:0≤K:=by unfold K;apply div_nonneg (mul_nonneg (by positivity) _ ) (sq_nonneg _);apply integral_nonneg;intro η;unfold labArrowSquare;exact Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  apply (measure_mono_ae hInc).trans
  apply (measure_union_le (A∪B) D).trans
  apply (add_le_add (measure_union_le A B) le_rfl).trans
  apply (add_le_add (add_le_add hA hB) hD).trans
  rw [←ENNReal.ofReal_add hK hK,←ENNReal.ofReal_add (add_nonneg hK hK) hK]
  apply ENNReal.ofReal_le_ofReal
  unfold K
  ring_nf
  exact le_rfl
#print axioms labSymmetric_countableMaximal
end
end ASEP1D
