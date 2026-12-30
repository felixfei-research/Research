import ASEPGenericFiniteTail
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem asepGenericFiniteWeakMoment {I α:Type*} [Fintype I] (l:Filter α) (μ:α→Measure (I→ℝ)) (ν:Measure (I→ℝ))
    [∀n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (h:∀k:I→ℝ,Tendsto (fun n=>∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂μ n) l (𝓝 (∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂ν)))
    (hI:∀n i,Integrable (fun x:I→ℝ=>(x i)^2) (μ n))
    (C:ℝ) (hC:0≤C) (hm:∀ᶠn in l,(∑i:I,∫x,(x i)^2 ∂μ n)≤C)
    (f:C(I→ℝ,ℂ)) (B:ℝ) (hB:0≤B) (hf:∀x,‖f x‖≤B):
    Tendsto (fun n=>∫x,f x ∂μ n) l (𝓝 (∫x,f x ∂ν)):=by
  apply asepGenericFiniteWeakCharacteristic l μ ν h _ f B hB hf
  intro δ hδ
  have H:∀ᶠn:ℕ in atTop,ν.real {x|∃i:I,(n:ℝ) < |x i|}<δ:=(asepGenericFiniteTailDecay ν).eventually (eventually_lt_nhds hδ)
  obtain ⟨N,hN⟩:=((H.and (eventually_ge_atTop (1:ℕ))).and (eventually_ge_atTop ⌈C/δ+1⌉₊)).exists
  let R:ℝ:=N
  have hR:0<R:=by unfold R;exact_mod_cast (show 0<N by omega)
  have hR1:1≤R:=by unfold R;exact_mod_cast hN.1.2
  have hR2:C/δ+1≤R:=(Nat.le_ceil _).trans (by unfold R;exact_mod_cast hN.2)
  have hδR:C/R^2<δ:=by
    apply (div_lt_iff₀ (sq_pos_of_pos hR)).2
    have h0:C<δ*R:=by
      have hH: C/δ<R:=by linarith
      linarith [(div_lt_iff₀ hδ).mp hH]
    exact h0.trans_le (mul_le_mul_of_nonneg_left (by nlinarith) hδ.le)
  refine ⟨R,hR,?_,hN.1.1⟩
  filter_upwards [hm] with n hn
  exact ((asepGenericFiniteTailMoment (μ n) (hI n) R hR).trans (div_le_div_of_nonneg_right hn (sq_nonneg R))).trans_lt hδR
#print axioms asepGenericFiniteWeakMoment
end
end ASEPTwoPin
