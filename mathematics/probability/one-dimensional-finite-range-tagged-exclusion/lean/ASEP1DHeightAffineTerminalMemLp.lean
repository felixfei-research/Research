import ASEP1DHeightQuadraticL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem heightAffineLinear_integral_memLp (S V:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (N:ℕ) (y c:ℝ) (T:NNReal):
    MemLp (fun a=>∫v in 0..(T:ℝ),heightAffineLinear S V ρ N y c a v) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  let G:=fun v η=>c*(∑k∈V,heightBoxDerivativeWeight N (y+c*v) k*labCenteredOcc ρ η k)
  have hG:Measurable (Function.uncurry G):=by
    change Measurable (fun q:ℝ×(ℤ→Bool)=>c*(∑k∈V,heightBoxDerivativeWeight N (y+c*q.1) k*labCenteredOcc ρ q.2 k))
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro k hk
    exact ((heightBoxDerivativeWeight_measurable N k).comp (by fun_prop)).mul ((labCenteredOcc_measurable ρ k).comp measurable_snd)
  have hB:∀v η,|G v η|≤|c| *((V.card:ℝ)/N):=by
    intro v η
    unfold G
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑_k∈V,(1:ℝ)/N:=by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (labCenteredOcc_bound ρ hρ hρ1 _ k)).trans (heightBoxDerivativeWeight_bound N _ _)
      _ = _:=by simp [div_eq_mul_inv]
  exact heightMovingIntegral_memLp S ρ hρ hρ1 p hp T G hG _ hB
theorem heightAffineFieldRate_integral_memLp (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (N:ℕ) (hN:0<N) (y c:ℝ) (T:NNReal):
    let V:=heightAffineClipBox N y c T
    MemLp (fun a=>∫v in 0..(T:ℝ),labFieldRate S (labCurrentSupport S V) p (heightMovingField S V N (heightAffineClip y c T) v.toNNReal) (actualLabOccupation S a v.toNNReal))
      2 (pathLaw S ρ hρ hρ1 p hp):=by
  dsimp only
  let V:=heightAffineClipBox N y c T
  let D:=labCurrentSupport S V
  let q:=heightMovingField S V N (heightAffineClip y c T)
  let G:=fun (v:ℝ) (η:ℤ→Bool)=>labFieldRate S D p (q v.toNNReal) η
  have hq:∀u z,Measurable (fun s:NNReal=>q s u z):=
    heightMovingField_measurable S V N (heightAffineClip y c T) |c| (abs_nonneg _) (heightAffineClip_lipschitz y c T)
  have hG:Measurable (Function.uncurry G):=labMovingFieldRate_measurable S D p q hq
  have hB:∀v η,|G v η|≤labFieldRateBound S D p 1:=fun v η=>
    labFieldRate_bound S D D p hp (q v.toNNReal) (labCurrentField_support S V _) 1 (by norm_num)
      (heightMovingField_uniformBound S V N hN (heightAffineClip y c T) (heightAffineClipBox_support N y c T) v.toNNReal) η
  exact heightMovingIntegral_memLp S ρ hρ hρ1 p hp T G hG _ hB
theorem heightAffineDifference_memLp (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (N:ℕ) (hN:0<N) (y:ℝ) (T:NNReal):
    MemLp (fun a=>heightAffineDifference S p ρ N y T a T) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  let c:=heightCharacteristic S ρ p
  let V:=heightAffineClipBox N y c T
  let D:=labCurrentSupport S V
  let q:=heightMovingField S V N (heightAffineClip y c T)
  let M:=labMovingFieldMartingale S D p q T
  let F:=fun a=>∫v in 0..(T:ℝ),labFieldRate S D p (q v.toNNReal) (actualLabOccupation S a v.toNNReal)
  let L:=fun a=>∫v in 0..(T:ℝ),heightAffineLinear S V ρ N y c a v
  let j:=ρ*taggedVelocity S ρ p
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hM:MemLp M 2 μ:=(heightMovingField_terminalL2 S V hS ρ hρ hρ1 p hp hpos N hN (heightAffineClip y c T) |c| (abs_nonneg _) (heightAffineClip_lipschitz y c T) (heightAffineClipBox_support N y c T) T).1
  have hF:MemLp F 2 μ:=heightAffineFieldRate_integral_memLp S ρ hρ hρ1 p hp N hN y c T
  have hL:MemLp L 2 μ:=heightAffineLinear_integral_memLp S V ρ hρ hρ1 p hp N y c T
  have hJ:MemLp (fun _=>j*(T:ℝ)) 2 μ:=memLp_const _
  have he:(fun a=>heightAffineDifference S p ρ N y T a T)=ᵐ[μ] fun a=>M a+F a-j*T-L a:=by
    filter_upwards [heightAffinePath_identityAE S hS ρ hρ hρ1 p hp N hN y c T] with a ha
    have H:=ha T le_rfl
    change heightAffineDifference S p ρ N y T a T=labMovingFieldTotal S D q a T-j*T-L a at H
    change heightAffineDifference S p ρ N y T a T=M a+F a-j*T-L a
    unfold M labMovingFieldMartingale F
    linarith
  exact (memLp_congr_ae he).mpr (((hM.add hF).sub hJ).sub hL)
#print axioms heightAffineDifference_memLp
end
end ASEP1D
