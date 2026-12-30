import ASEP1DHeightBoxPointComparison
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem heightFloor_differenceBound (u v:ℝ):
    |((⌊u⌋:ℤ):ℝ)-((⌊v⌋:ℤ):ℝ)|≤|u-v|+1:=by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le u,Int.floor_le v,Int.lt_floor_add_one u,Int.lt_floor_add_one v,le_abs_self (u-v),neg_le_abs (u-v)]
theorem heightAffinePointDifference_gridCompare (S:Finset ℤ) (p:ℤ→ℝ) (ρ:ℝ) (N:ℕ) (hN:0<N)
    (y u:ℝ) (T t:NNReal) (ht:t≤T) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (R:ℤ) (d δ:ℝ) (hδ:0≤δ) (hNd:(N:ℝ)≤d) (hy:|y-u|+1≤d)
    (hR:∀k∈heightAffineClipBox N u (heightCharacteristic S ρ p) T,|k|≤R)
    (hy0:|⌊y⌋|≤R) (hyt:|⌊y+heightCharacteristic S ρ p*t⌋|≤R)
    (h:∀x z:ℤ,|x|≤R→|z|≤R→|(z:ℝ)-x|≤d→∀v:NNReal,v≤T→
      |actualCenteredHeight S ρ p a z v-actualCenteredHeight S ρ p a x v|≤δ):
    |heightAffinePointDifference S p ρ y a t|≤|heightAffineDifference S p ρ N u T a t|+4*δ:=by
  let c:=heightCharacteristic S ρ p
  have h0:|⌊u⌋|≤R:=by
    apply hR
    have H:=heightAffineClipBox_support N u c T 0
    have hm:⌊heightAffineClip u c T 0⌋∈Finset.Icc ⌊heightAffineClip u c T 0⌋ (⌊heightAffineClip u c T 0⌋+(N:ℤ)):=Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    simpa [heightAffineClip] using H hm
  have h1:|⌊u+c*t⌋|≤R:=by
    apply hR
    have H:=heightAffineClipBox_support N u c T t
    have hm:⌊heightAffineClip u c T t⌋∈Finset.Icc ⌊heightAffineClip u c T t⌋ (⌊heightAffineClip u c T t⌋+(N:ℤ)):=Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    simpa only [heightAffineClip_eq u c T t ht] using H hm
  have hd0:|((⌊y⌋:ℤ):ℝ)-((⌊u⌋:ℤ):ℝ)|≤d:=(heightFloor_differenceBound y u).trans hy
  have hd1:|((⌊y+c*t⌋:ℤ):ℝ)-((⌊u+c*t⌋:ℤ):ℝ)|≤d:=by
    apply (heightFloor_differenceBound _ _).trans
    rw [show y+c*t-(u+c*t)=y-u by ring]
    exact hy
  have H0:=h ⌊u⌋ ⌊y⌋ h0 hy0 hd0 0 (zero_le _)
  have H1:=h ⌊u+c*t⌋ ⌊y+c*t⌋ h1 hyt hd1 t ht
  have H2:=heightAffinePointDifference_compare S p ρ N hN u T t ht a R δ hδ hR (fun x z hx hz hd v hv=>h x z hx hz (hd.trans hNd) v hv)
  have he:heightAffinePointDifference S p ρ y a t=heightAffinePointDifference S p ρ u a t+
    (actualCenteredHeight S ρ p a ⌊y+c*t⌋ t-actualCenteredHeight S ρ p a ⌊u+c*t⌋ t)-
    (actualCenteredHeight S ρ p a ⌊y⌋ 0-actualCenteredHeight S ρ p a ⌊u⌋ 0):=by
    unfold heightAffinePointDifference c
    ring
  rw [he]
  have H3:|heightAffinePointDifference S p ρ u a t+
    (actualCenteredHeight S ρ p a ⌊y+c*t⌋ t-actualCenteredHeight S ρ p a ⌊u+c*t⌋ t)-
    (actualCenteredHeight S ρ p a ⌊y⌋ 0-actualCenteredHeight S ρ p a ⌊u⌋ 0)|≤
      |heightAffinePointDifference S p ρ u a t|+
      |actualCenteredHeight S ρ p a ⌊y+c*t⌋ t-actualCenteredHeight S ρ p a ⌊u+c*t⌋ t|+
      |actualCenteredHeight S ρ p a ⌊y⌋ 0-actualCenteredHeight S ρ p a ⌊u⌋ 0|:=
      (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
  linarith
#print axioms heightFloor_differenceBound
#print axioms heightAffinePointDifference_gridCompare
end
end ASEP1D
