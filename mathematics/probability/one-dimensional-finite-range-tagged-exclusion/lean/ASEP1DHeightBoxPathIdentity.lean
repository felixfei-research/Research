import ASEP1DHeightBoxPathProduct
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem heightBoxPath_centeredIdentity (S V:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (N:ℕ) (hN:0<N) (y c:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (hF:∀t:NNReal,(labFieldJumpTimes S (labCurrentSupport S V) a t).Finite)
    (hc:∀k t,(cutCrossingTimes S a k t).Finite)
    (hs:∀x z:ℤ,x≤z→∀t:NNReal,actualCenteredHeight S ρ p a z t-actualCenteredHeight S ρ p a x t=
      -(∑k∈Finset.Ioc x z,labCenteredOcc ρ (actualLabOccupation S a t) k)) (T:NNReal)
    (hV:∀t:NNReal,t≤T→Finset.Icc ⌊y+c*t⌋ (⌊y+c*t⌋+(N:ℤ))⊆V):
    heightBoxPhysicalAverage S V ρ p N (y+c*T) a T-heightBoxPhysicalAverage S V ρ p N y a 0=
      labMovingFieldTotal S (labCurrentSupport S V) (heightMovingField S V N (fun t=>y+c*t)) a T-
      ρ*taggedVelocity S ρ p*T-
      (∫s in 0..(T:ℝ),c*(∑k∈V,heightBoxDerivativeWeight N (y+c*s) k*labCenteredOcc ρ (actualLabOccupation S a s.toNNReal) k)):=by
  let J:=(hF T).toFinset
  let j:=ρ*taggedVelocity S ρ p
  have hbase(k:ℤ)(hk:k∈V):heightRawBase S ρ a k=actualCenteredHeight S ρ p a k 0:=by
    have h:=heightRawStep_physical S V ρ p a hF hc T 0 (zero_le _) k hk
    have he:heightRawStep S ρ a J k 0=heightRawBase S ρ a k:=by
      unfold heightRawStep
      rw [Finset.sum_eq_zero fun v hv=>if_neg (by have H:=((Set.Finite.mem_toFinset _).mp hv).1;exact not_le.mpr (NNReal.coe_pos.mpr H)),add_zero]
    simpa [J,he] using h
  have Hfinal:(∑k∈V,heightBoxWeight N (y+c*T) k*heightRawStep S ρ a J k T)=
      heightBoxPhysicalAverage S V ρ p N (y+c*T) a T+j*T:=by
    have H(k:ℤ)(hk:k∈V):heightRawStep S ρ a J k T=actualCenteredHeight S ρ p a k T+j*T:=
      heightRawStep_physical S V ρ p a hF hc T T le_rfl k hk
    rw [Finset.sum_congr rfl (fun k hk=>by rw [H k hk])]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,←Finset.sum_mul,heightBoxWeight_mass N hN _ V (hV T le_rfl),one_mul]
    rfl
  have Hinitial:(∑k∈V,heightBoxWeight N y k*heightRawBase S ρ a k)=heightBoxPhysicalAverage S V ρ p N y a 0:=by
    unfold heightBoxPhysicalAverage
    apply Finset.sum_congr rfl
    intro k hk
    rw [hbase k hk]
  have HI:(∫s in 0..(T:ℝ),∑k∈V,heightBoxTimeSlope N (y+c*s) c k*heightRawStep S ρ a J k s)=
      -(∫s in 0..(T:ℝ),c*(∑k∈V,heightBoxDerivativeWeight N (y+c*s) k*labCenteredOcc ρ (actualLabOccupation S a s.toNNReal) k)):=by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hst
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hst
    have he:(s.toNNReal:ℝ)=s:=Real.coe_toNNReal _ hst.1
    have hts:s.toNNReal≤T:=by exact NNReal.coe_le_coe.mp (by rw [he];exact hst.2)
    have hvs:Finset.Icc ⌊y+c*s⌋ (⌊y+c*s⌋+(N:ℤ))⊆V:=by simpa only [he] using hV s.toNNReal hts
    change (∑k∈V,heightBoxTimeSlope N (y+c*s) c k*heightRawStep S ρ a J k s)=-(c*(∑k∈V,heightBoxDerivativeWeight N (y+c*s) k*labCenteredOcc ρ (actualLabOccupation S a s.toNNReal) k))
    rw [heightBoxTimeSlope_weightedEndpoints N (y+c*s) c V hvs]
    have hm:⌊y+c*s⌋∈V:=hvs (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
    have hb:⌊y+c*s⌋+(N:ℤ)∈V:=hvs (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
    have H(k:ℤ)(hk:k∈V):heightRawStep S ρ a J k s=actualCenteredHeight S ρ p a k s.toNNReal+j*s:=by
      have h:=heightRawStep_physical S V ρ p a hF hc T s.toNNReal hts k hk
      simpa only [he] using h
    rw [H _ hb,H _ hm]
    have hl:=heightBoxTimeSlope_centeredDerivative S V N hN ρ p (y+c*s) c hvs a s.toNNReal (fun x z hx=>hs x z hx _)
    rw [heightBoxTimeSlope_weightedEndpoints N (y+c*s) c V hvs] at hl
    convert hl using 1 <;> ring
  have H:=heightBoxPath_rawIdentity S V ρ p N y c a hF hc T
  change (∑k∈V,heightBoxWeight N (y+c*T) k*heightRawStep S ρ a J k T)-_=_ at H
  rw [Hfinal,Hinitial,HI] at H
  change _ = _ - j*T - _
  linarith
#print axioms heightBoxPath_centeredIdentity
end
end ASEP1D
