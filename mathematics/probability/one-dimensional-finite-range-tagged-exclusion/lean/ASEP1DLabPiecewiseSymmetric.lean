import ASEP1DLabPiecewiseMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def labPieceSymmetricIntegral (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (τ:ℕ→NNReal) (n:ℕ) (t:NNReal) (a:LabTrajectory):ℝ:=
  (∑i∈Finset.range n,(labTrajectoryIntegral (τ i) (labTimeClip (τ i) (τ (i+1)) t) (labEnvGenerator S p (R i) L (F i)) a+
    labTrajectoryIntegral (τ i) (labTimeClip (τ i) (τ (i+1)) t) (labEnvGenerator S (reversedLineRate p) (R i) L (F i)) a))/2
theorem labPieceSymmetric_identityAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal):
    ∀ᵐa∂labMixtureLaw S ρ hρ hρ1 p hp,
      2*labPieceSymmetricIntegral S p R L F τ n t a=-(labPieceForward S p R L F τ n t a+labPieceBackward S p R L F τ n (τ 0) a-labPieceBackward S p R L F τ n t a):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let c:=fun i=>labTimeClip (τ i) (τ (i+1)) t
  have hc(i:ℕ):τ i≤c i∧c i≤τ (i+1):=labTimeClip_bounds _ _ (hτ (Nat.le_succ i)) _
  have hAE:∀ᵐa∂μ,∀i:ℕ,labBackwardResidual S p (R i) L (F i) (τ i) (c i) a+labBackwardResidual S p (R i) L (F i) (c i) (τ (i+1)) a=labBackwardResidual S p (R i) L (F i) (τ i) (τ (i+1)) a:=by
    rw [ae_all_iff]
    intro i
    exact labBackwardResidual_addAE S hS ρ hρ hρ1 p hp (τ i) (c i) (τ (i+1)) (hc i).1 (hc i).2 (R i) L (hR i) hL hZ (F i) (hF i) (hM i) (C i) (hC i)
  filter_upwards [hAE] with a ha
  rw [labPieceBackward_terminal S p R L F τ hτ n a]
  unfold labPieceSymmetricIntegral labPieceForward labPieceBackward
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
  have H(i:ℕ):labTrajectoryIntegral (τ i) (c i) (labEnvGenerator S p (R i) L (F i)) a+
      labTrajectoryIntegral (τ i) (c i) (labEnvGenerator S (reversedLineRate p) (R i) L (F i)) a=
      -(labForwardResidual S p (R i) L (F i) (τ i) (c i) a+labBackwardResidual S p (R i) L (F i) (τ i) (τ (i+1)) a-labBackwardResidual S p (R i) L (F i) (c i) (τ (i+1)) a):=by
    have H:=labResidual_sum S p (R i) L (F i) (τ i) (c i) a
    linarith [ha i]
  rw [show ∀x:ℝ,2*(x/2)=x by intro x;ring]
  exact Finset.sum_congr rfl fun i _=>H i
theorem labPieceSymmetric_countableMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (ε:ℝ) (hε:0<ε) (times:ℕ→NNReal):
    (labMixtureLaw S ρ hρ hρ1 p hp) {a|∃j:ℕ,ε < |labPieceSymmetricIntegral S p R L F τ n (times j) a|}≤
      ENNReal.ofReal (12*labPieceEnergy S ρ hρ hρ1 p R L F τ n/ε^2):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let M:=labPieceForward S p R L F τ n
  let N:=labPieceBackward S p R L F τ n
  let A:={a:LabTrajectory|∃j:ℕ,ε/2 < |M (times j) a|}
  let B:={a:LabTrajectory|∃j:ℕ,ε/2 < |N (times j) a|}
  let D:={a:LabTrajectory|ε/2 < |N (τ 0) a|}
  have hAE:∀ᵐa∂μ,∀j:ℕ,2*labPieceSymmetricIntegral S p R L F τ n (times j) a=-(M (times j) a+N (τ 0) a-N (times j) a):=by
    rw [ae_all_iff]
    intro j
    exact labPieceSymmetric_identityAE S hS ρ hρ hρ1 p hp R hR L (by omega) hZ F hF hM C hC τ hτ n (times j)
  have hInc:∀ᵐa∂μ,(∃j:ℕ,ε < |labPieceSymmetricIntegral S p R L F τ n (times j) a|)→a∈A∪B∪D:=by
    filter_upwards [hAE] with a ha h
    obtain ⟨j,hj⟩:=h
    by_contra hh
    have hA:|M (times j) a|≤ε/2:=le_of_not_gt (fun h=>hh (Or.inl (Or.inl ⟨j,h⟩)))
    have hB:|N (times j) a|≤ε/2:=le_of_not_gt (fun h=>hh (Or.inl (Or.inr ⟨j,h⟩)))
    have hD:|N (τ 0) a|≤ε/2:=le_of_not_gt (fun h=>hh (Or.inr h))
    have H:|M (times j) a+N (τ 0) a-N (times j) a|≤(ε/2+ε/2)+ε/2:=(abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hD)) hB)
    have he:M (times j) a+N (τ 0) a-N (times j) a=-(2*labPieceSymmetricIntegral S p R L F τ n (times j) a):=by linarith [ha j]
    rw [he,abs_neg,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at H
    linarith
  let K:=labPieceEnergy S ρ hρ hρ1 p R L F τ n/(ε/2)^2
  have hA:μ A≤ENNReal.ofReal K:=labPieceForward_countableMaximal S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n (ε/2) (by positivity) times
  have hB:μ B≤ENNReal.ofReal K:=labPieceBackward_countableMaximal S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n (ε/2) (by positivity) times
  have hD:μ D≤ENNReal.ofReal K:=by
    apply (measure_mono (show D⊆{a|∃j:ℕ,ε/2 < |N ((fun _=>τ 0) j) a|} from fun a ha=>⟨0,ha⟩)).trans
    exact labPieceBackward_countableMaximal S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n (ε/2) (by positivity) (fun _=>τ 0)
  have hK:0≤K:=by unfold K labPieceEnergy;apply div_nonneg _ (sq_nonneg _);apply Finset.sum_nonneg;intro i hi;apply mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ _))));apply integral_nonneg;intro η;unfold labArrowSquare;exact Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  apply (measure_mono_ae hInc).trans
  apply (measure_union_le (A∪B) D).trans
  apply (add_le_add (measure_union_le A B) le_rfl).trans
  apply (add_le_add (add_le_add hA hB) hD).trans
  rw [←ENNReal.ofReal_add hK hK,←ENNReal.ofReal_add (add_nonneg hK hK) hK]
  apply ENNReal.ofReal_le_ofReal
  unfold K
  ring_nf
  exact le_rfl
#print axioms labPieceSymmetric_identityAE
#print axioms labPieceSymmetric_countableMaximal
end
end ASEP1D
