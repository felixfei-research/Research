import ASEP1DHeightSpatialBoxTail
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
theorem heightBoxPointError_pointBound (S V:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (N:ℕ) (hN:0<N) (y:ℝ)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (δ:ℝ) (hδ:0≤δ)
    (h:∀k∈Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ)),|actualCenteredHeight S ρ p a k t-actualCenteredHeight S ρ p a ⌊y⌋ t|≤δ):
    |heightBoxPointError S V ρ p N y a t|≤δ:=by
  unfold heightBoxPointError heightBoxPhysicalAverage
  rw [←Finset.sum_subset hV (fun k hk hn=>by rw [heightBoxWeight_support N y k hn,zero_mul])]
  have H:=heightBoxWeight_massCore N hN y
  conv_lhs => rw [←one_mul (actualCenteredHeight S ρ p a ⌊y⌋ t),←H,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑k∈Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ)),heightBoxWeight N y k*δ:=by
      apply Finset.sum_le_sum
      intro k hk
      rw [←mul_sub,abs_mul,abs_of_nonneg (heightBoxWeight_nonneg N y k)]
      exact mul_le_mul_of_nonneg_left (h k hk) (heightBoxWeight_nonneg N y k)
    _=_:=by rw [←Finset.sum_mul,H,one_mul]
theorem heightBoxPointError_affineBound (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (N:ℕ) (hN:0<N) (y c:ℝ) (T t:NNReal) (ht:t≤T)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (R:ℤ) (δ:ℝ) (hδ:0≤δ)
    (hR:∀k∈heightAffineClipBox N y c T,|k|≤R)
    (h:∀x z:ℤ,|x|≤R→|z|≤R→|(z:ℝ)-x|≤N→
      |actualCenteredHeight S ρ p a z t-actualCenteredHeight S ρ p a x t|≤δ):
    |heightBoxPointError S (heightAffineClipBox N y c T) ρ p N (y+c*t) a t|≤δ:=by
  have hV:=heightAffineClipBox_support N y c T t
  rw [heightAffineClip_eq y c T t ht] at hV
  apply heightBoxPointError_pointBound S _ ρ p N hN _ hV a t δ hδ
  intro k hk
  have H:=Finset.mem_Icc.mp hk
  have hm:⌊y+c*t⌋∈Finset.Icc ⌊y+c*t⌋ (⌊y+c*t⌋+(N:ℤ)):=Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hdk:|(k:ℝ)-((⌊y+c*t⌋:ℤ):ℝ)|≤N:=by
    have h0:((⌊y+c*t⌋:ℤ):ℝ)≤k:=by exact_mod_cast H.1
    rw [abs_of_nonneg (sub_nonneg.mpr h0)]
    exact_mod_cast (show k-⌊y+c*t⌋≤(N:ℤ) by omega)
  exact h _ _ (hR _ (hV hm)) (hR _ (hV hk)) hdk
theorem heightAffinePointDifference_compare (S:Finset ℤ) (p:ℤ→ℝ) (ρ:ℝ) (N:ℕ) (hN:0<N) (y:ℝ) (T t:NNReal) (ht:t≤T)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (R:ℤ) (δ:ℝ) (hδ:0≤δ)
    (hR:∀k∈heightAffineClipBox N y (heightCharacteristic S ρ p) T,|k|≤R)
    (h:∀x z:ℤ,|x|≤R→|z|≤R→|(z:ℝ)-x|≤N→∀v:NNReal,v≤T→
      |actualCenteredHeight S ρ p a z v-actualCenteredHeight S ρ p a x v|≤δ):
    |heightAffinePointDifference S p ρ y a t|≤|heightAffineDifference S p ρ N y T a t|+2*δ:=by
  let c:=heightCharacteristic S ρ p
  let V:=heightAffineClipBox N y c T
  let E:=heightBoxPointError S V ρ p N (y+c*t) a t
  let F:=heightBoxPointError S V ρ p N y a 0
  have hE:|E|≤δ:=heightBoxPointError_affineBound S ρ p N hN y c T t ht a R δ hδ hR (fun x z hx hz hd=>h x z hx hz hd t ht)
  have hF:|F|≤δ:=by
    have H:=heightBoxPointError_affineBound S ρ p N hN y c T 0 (zero_le _) a R δ hδ hR (fun x z hx hz hd=>h x z hx hz hd 0 (zero_le _))
    simpa [F,V] using H
  have he:heightAffinePointDifference S p ρ y a t=heightAffineDifference S p ρ N y T a t-E+F:=by
    unfold heightAffinePointDifference heightAffineDifference E F heightBoxPointError c V;ring
  rw [he]
  linarith [(abs_add_le (heightAffineDifference S p ρ N y T a t-E) F).trans (add_le_add_right (abs_sub _ _) _)]
#print axioms heightBoxPointError_pointBound
#print axioms heightAffinePointDifference_compare
end
end ASEP1D
