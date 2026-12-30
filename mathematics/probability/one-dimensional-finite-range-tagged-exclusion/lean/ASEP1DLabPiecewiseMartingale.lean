import ASEP1DLabPiecewiseBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem labPieceForward_weightZero (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal)
    (g:LabTrajectory→ℝ) (hg:@Measurable _ _ (labPast t) _ g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    (∫a,g a*(labPieceForward S p R L F τ n (τ n) a-labPieceForward S p R L F τ n t a)∂labMixtureLaw S ρ hρ hρ1 p hp)=0:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  have hgM:Measurable g:=hg.mono (labPast_le t) le_rfl
  let c:=fun i=>labTimeClip (τ i) (τ (i+1)) t
  have hc(i:ℕ):τ i≤c i∧ c i≤τ (i+1):=labTimeClip_bounds _ _ (hτ (Nat.le_succ i)) _
  let X:=fun i=>labForwardResidual S p (R i) L (F i) (τ i) (τ (i+1))
  let Y:=fun i=>labForwardResidual S p (R i) L (F i) (τ i) (c i)
  let V:=fun i a=>g a*(X i a-Y i a)
  have hX(i:ℕ):Measurable (X i):=(labForwardResidual_past S p (R i) L (F i) (hM i) _ _ (hτ (Nat.le_succ i))).mono (labPast_le _) le_rfl
  have hY(i:ℕ):Measurable (Y i):=(labForwardResidual_past S p (R i) L (F i) (hM i) _ _ (hc i).1).mono (labPast_le _) le_rfl
  have hI(i:ℕ):Integrable (V i) μ:=by
    let B:=2*C i+((∑z∈S,p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))*((τ (i+1):ℝ)-(τ i:ℝ))
    let D:=2*C i+((∑z∈S,p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))*((c i:ℝ)-(τ i:ℝ))
    have hB:∀a,|X i a|≤B:=labForwardResidual_bound S p hp _ _ (hτ (Nat.le_succ i)) _ L (hR i) (by omega) _ _ (hC i)
    have hD:∀a,|Y i a|≤D:=labForwardResidual_bound S p hp _ _ (hc i).1 _ L (hR i) (by omega) _ _ (hC i)
    apply Integrable.of_bound (hgM.mul ((hX i).sub (hY i))).stronglyMeasurable.aestronglyMeasurable (K*(B+D))
    exact Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hgK a) ((abs_sub _ _).trans (add_le_add (hB a) (hD a))) (abs_nonneg _) hK
  have h0(i:ℕ):(∫a,V i a∂μ)=0:=by
    by_cases hti:τ (i+1)≤t
    · have hc':c i=τ (i+1):=labTimeClip_above _ _ _ (hτ (Nat.le_succ i)) hti
      unfold V X Y
      simp_rw [hc',sub_self,mul_zero,integral_zero]
    · have ht':t≤τ (i+1):=le_of_not_ge hti
      have htc:t≤c i:=by unfold c labTimeClip;rw [min_eq_left ht'];exact le_max_right _ _
      let E:=labForwardResidual S p (R i) L (F i) (c i) (τ (i+1))
      have hAE:∀ᵐa∂μ,X i a-Y i a=E a:=(labForwardResidual_addAE S hS ρ hρ hρ1 p hp (τ i) (c i) (τ (i+1)) (hc i).1 (hc i).2 (R i) L (hR i) (by omega) hZ (F i) (hF i) (hM i) (C i) (hC i)).mono fun a ha=>by change Y i a+E a=X i a at ha;linarith
      calc
        _=∫a,g a*E a∂μ:=integral_congr_ae (hAE.mono fun a ha=>by unfold V;rw [ha])
        _=0:=labForwardResidual_weightZero S hS hSym ρ hρ hρ1 p hp hpos (R i) L (hR i) hL hZ (F i) (hF i) (hM i) (C i) (hC i) (c i) (τ (i+1)) (hc i).2 g (hg.mono (labPast_mono htc) le_rfl) K hK hgK
  simp_rw [labPieceForward_terminal S p R L F τ hτ n]
  unfold labPieceForward
  change (∫a,g a*((∑i∈Finset.range n,X i a)-(∑i∈Finset.range n,Y i a))∂μ)=0
  simp_rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  change (∫a,∑i∈Finset.range n,V i a∂μ)=0
  rw [integral_finset_sum _ (fun i _=>hI i)]
  simp_rw [h0,Finset.sum_const_zero]
theorem labPieceBackward_weightZero (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal)
    (g:LabTrajectory→ℝ) (hg:@Measurable _ _ (labFuture t) _ g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    (∫a,g a*(labPieceBackward S p R L F τ n (τ 0) a-labPieceBackward S p R L F τ n t a)∂labMixtureLaw S ρ hρ hρ1 p hp)=0:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  have hgM:Measurable g:=hg.mono (labFuture_le t) le_rfl
  let c:=fun i=>labTimeClip (τ i) (τ (i+1)) t
  have hc(i:ℕ):τ i≤c i∧ c i≤τ (i+1):=labTimeClip_bounds _ _ (hτ (Nat.le_succ i)) _
  let X:=fun i=>labBackwardResidual S p (R i) L (F i) (τ i) (τ (i+1))
  let Y:=fun i=>labBackwardResidual S p (R i) L (F i) (c i) (τ (i+1))
  let V:=fun i a=>g a*(X i a-Y i a)
  have hX(i:ℕ):Measurable (X i):=(labBackwardResidual_future S p (R i) L (F i) (hM i) _ _ (hτ (Nat.le_succ i))).mono (labFuture_le _) le_rfl
  have hY(i:ℕ):Measurable (Y i):=(labBackwardResidual_future S p (R i) L (F i) (hM i) _ _ (hc i).2).mono (labFuture_le _) le_rfl
  have hI(i:ℕ):Integrable (V i) μ:=by
    let B:=2*C i+((∑z∈S,reversedLineRate p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))*((τ (i+1):ℝ)-(τ i:ℝ))
    let D:=2*C i+((∑z∈S,reversedLineRate p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))*((τ (i+1):ℝ)-(c i:ℝ))
    have hB:∀a,|X i a|≤B:=labBackwardResidual_bound S p hp _ _ (hτ (Nat.le_succ i)) _ L (hR i) (by omega) _ _ (hC i)
    have hD:∀a,|Y i a|≤D:=labBackwardResidual_bound S p hp _ _ (hc i).2 _ L (hR i) (by omega) _ _ (hC i)
    apply Integrable.of_bound (hgM.mul ((hX i).sub (hY i))).stronglyMeasurable.aestronglyMeasurable (K*(B+D))
    exact Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hgK a) ((abs_sub _ _).trans (add_le_add (hB a) (hD a))) (abs_nonneg _) hK
  have h0(i:ℕ):(∫a,V i a∂μ)=0:=by
    by_cases hti:t≤τ i
    · have hc':c i=τ i:=labTimeClip_below _ _ _ hti
      unfold V X Y
      simp_rw [hc',sub_self,mul_zero,integral_zero]
    · have ht':τ i≤t:=le_of_not_ge hti
      have hct:c i≤t:=by unfold c labTimeClip;exact max_le ht' (min_le_left _ _)
      let E:=labBackwardResidual S p (R i) L (F i) (τ i) (c i)
      have hAE:∀ᵐa∂μ,X i a-Y i a=E a:=(labBackwardResidual_addAE S hS ρ hρ hρ1 p hp (τ i) (c i) (τ (i+1)) (hc i).1 (hc i).2 (R i) L (hR i) (by omega) hZ (F i) (hF i) (hM i) (C i) (hC i)).mono fun a ha=>by change E a+Y i a=X i a at ha;linarith
      calc
        _=∫a,g a*E a∂μ:=integral_congr_ae (hAE.mono fun a ha=>by unfold V;rw [ha])
        _=0:=labBackwardResidual_weightZero S hS hSym ρ hρ hρ1 p hp hpos (R i) L (hR i) hL hZ (F i) (hF i) (hM i) (C i) (hC i) (τ i) (c i) (hc i).1 g (hg.mono (labFuture_anti hct) le_rfl) K hK hgK
  simp_rw [labPieceBackward_terminal S p R L F τ hτ n]
  unfold labPieceBackward
  change (∫a,g a*((∑i∈Finset.range n,X i a)-(∑i∈Finset.range n,Y i a))∂μ)=0
  simp_rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  change (∫a,∑i∈Finset.range n,V i a∂μ)=0
  rw [integral_finset_sum _ (fun i _=>hI i)]
  simp_rw [h0,Finset.sum_const_zero]
#print axioms labPieceForward_weightZero
#print axioms labPieceBackward_weightZero
end
end ASEP1D
