import ASEP1DHeightAffineFluxIntegrable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem heightAffineTransport_errorAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (N:ℕ) (hN:0<N) (y:ℝ) (T:NNReal):
    let c:=heightCharacteristic S ρ p
    let V:=heightAffineClipBox N y c T
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,t≤T→
      |heightBoxPhysicalAverage S V ρ p N (y+c*t) a t-heightBoxPhysicalAverage S V ρ p N y a 0-
        labMovingFieldMartingale S (labCurrentSupport S V) p (heightMovingField S V N (heightAffineClip y c T)) t a+
        (∫s in 0..(t:ℝ),heightAffineQuadratic S V p ρ N y c a s)|≤
      (t:ℝ)*(2*((1+ρ)*heightKernelSecondMoment S p+|c|)/N):=by
  dsimp only
  let c:=heightCharacteristic S ρ p
  let V:=heightAffineClipBox N y c T
  let D:=labCurrentSupport S V
  let q:=heightMovingField S V N (heightAffineClip y c T)
  let j:=ρ*taggedVelocity S ρ p
  let B:=2*((1+ρ)*heightKernelSecondMoment S p+|c|)/N
  filter_upwards [heightAffinePath_identityAE S hS ρ hρ hρ1 p hp N hN y c T] with a ha
  intro t ht
  let F:=fun s:ℝ=>labFieldRate S D p (q s.toNNReal) (actualLabOccupation S a s.toNNReal)
  let L:=heightAffineLinear S V ρ N y c a
  let Q:=heightAffineQuadratic S V p ρ N y c a
  have hq:∀u z,Measurable (fun s:NNReal=>q s u z):=
    heightMovingField_measurable S V N (heightAffineClip y c T) |c| (abs_nonneg _) (heightAffineClip_lipschitz y c T)
  have hF:Measurable F:=by
    unfold F
    let G:=fun s:ℝ=>((s,actualLabOccupation S a s.toNNReal):ℝ×(ℤ→Bool))
    have hG:Measurable G:=measurable_id.prodMk (heightAffine_occ_measurable S a)
    have H:= (labMovingFieldRate_measurable S D p q hq).comp hG
    change Measurable (fun s:ℝ=>labFieldRate S D p (q s.toNNReal) (actualLabOccupation S a s.toNNReal)) at H
    exact H
  have hFI:IntervalIntegrable F volume 0 t:=by
    apply heightBounded_intervalIntegrable F hF (labFieldRateBound S D p 1)
    intro s
    exact labFieldRate_bound S D D p hp (q s.toNNReal) (labCurrentField_support S V _) 1 (by norm_num)
      (heightMovingField_uniformBound S V N hN (heightAffineClip y c T) (heightAffineClipBox_support N y c T) s.toNNReal) _
  have hLI:IntervalIntegrable L volume 0 t:=heightBounded_intervalIntegrable L
    (heightAffineLinear_measurable S V ρ N y c a) _ (heightAffineLinear_bound S V ρ hρ hρ1 N y c a) _ _
  have hQI:IntervalIntegrable Q volume 0 t:=heightBounded_intervalIntegrable Q
    (heightAffineQuadratic_measurable S V p ρ N y c a) _ (heightAffineQuadratic_bound S V p ρ hρ hρ1 N y c a) _ _
  have hjI:IntervalIntegrable (fun _=>j) volume (0:ℝ) t:=intervalIntegrable_const
  have hbound:∀s∈uIoc (0:ℝ) (t:ℝ),|F s-j-L s+Q s|≤B:=by
    intro s hs
    rw [uIoc_of_le (NNReal.coe_nonneg _)] at hs
    have he:(s.toNNReal:ℝ)=s:=Real.coe_toNNReal _ hs.1.le
    have ht':s.toNNReal≤T:=NNReal.coe_le_coe.mp (by rw [he];exact hs.2.trans (NNReal.coe_le_coe.mpr ht))
    have hV:=heightAffineClipBox_support N y c T s.toNNReal
    rw [heightAffineClip_eq y c T _ ht',he] at hV
    have H:=heightBox_physicalCharacteristicDriftError_unconditional S V p hp N hN (y+c*s) ρ hρ hρ1 (actualLabOccupation S a s.toNNReal) hV
    unfold F q heightMovingField L heightAffineLinear Q heightAffineQuadratic j taggedVelocity
    rw [heightAffineClip_eq y c T _ ht',he]
    have hJ:ρ*((1-ρ)*meanJump S p)=ρ*(1-ρ)*meanJump S p:=by ring
    rw [hJ]
    exact H
  have HH:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(t:ℝ)) (C:=B)
    (f:=fun s=>F s-j-L s+Q s) (fun s hs=>by rw [Real.norm_eq_abs];exact hbound s hs)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)] at HH
  have hh:(∫s in 0..(t:ℝ), F s-j-L s+Q s)=
      (∫s in 0..(t:ℝ),F s)-j*t-(∫s in 0..(t:ℝ),L s)+(∫s in 0..(t:ℝ),Q s):=by
    rw [intervalIntegral.integral_add ((hFI.sub hjI).sub hLI) hQI,
      intervalIntegral.integral_sub (hFI.sub hjI) hLI,intervalIntegral.integral_sub hFI hjI,intervalIntegral.integral_const]
    simp [smul_eq_mul,mul_comm]
  rw [hh] at HH
  have he:=ha t ht
  change _ = labMovingFieldTotal S D q a t-j*t-(∫s in 0..(t:ℝ),L s) at he
  change |heightBoxPhysicalAverage S V ρ p N (y+c*t) a t-heightBoxPhysicalAverage S V ρ p N y a 0-
    labMovingFieldMartingale S D p q t a+(∫s in 0..(t:ℝ),Q s)|≤_
  rw [he]
  unfold labMovingFieldMartingale
  change |labMovingFieldTotal S D q a t-j*t-(∫s in 0..(t:ℝ),L s)-
    (labMovingFieldTotal S D q a t-(∫s in 0..(t:ℝ),F s))+(∫s in 0..(t:ℝ),Q s)|≤_
  convert HH using 1 <;> ring
#print axioms heightAffineTransport_errorAE
end
end ASEP1D
