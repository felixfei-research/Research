import ASEP1DNearestRankZero
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem heightRankLevel_mono (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
      Monotone (fun x:ℤ=>ρ*((x:ℝ)-taggedVelocity S ρ p*t)-actualCenteredHeight S ρ p a x t):=by
  filter_upwards [actualHeightSpatial_differenceAE S hS ρ hρ hρ1 p hp] with a h
  intro t x y hxy
  have H:=h x y t
  have hc:0≤labIntervalCount S a x y t:=by
    unfold labIntervalCount
    rw [orderedIntervalCount_of_le _ _ _ hxy]
    exact Finset.sum_nonneg fun r _=>by unfold occupationInt;split_ifs <;> norm_num
  have hc':0≤(labIntervalCount S a x y t:ℝ):=by exact_mod_cast hc
  linarith
theorem heightRankInversionAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀D:ℤ,∀b:ℝ,
      0<D→0≤b→3*b+ρ<ρ*D→
      |(actualOrderRank S a t:ℝ)|≤b→
      |actualCenteredHeight S ρ p a ⌊taggedVelocity S ρ p*t⌋ t|≤b→
      (∀x:ℤ,|x-⌊taggedVelocity S ρ p*t⌋|≤D→
        |actualCenteredHeight S ρ p a x t-actualCenteredHeight S ρ p a ⌊taggedVelocity S ρ p*t⌋ t|≤b)→
      |tagPosition S a t-⌊taggedVelocity S ρ p*t⌋|≤D:=by
  filter_upwards [heightRankLevel_mono S hS ρ hρ hρ1 p hp,actualCenteredRankHeightAE S hS ρ hρ hρ1 p hp] with a mono rank
  intro t D b hD hb hsmall hR hH hLoc
  let A:=taggedVelocity S ρ p*t
  let y:ℤ:=⌊A⌋
  let H:=fun x:ℤ=>actualCenteredHeight S ρ p a x t
  let R:=fun x:ℤ=>ρ*((x:ℝ)-A)-H x
  have htag:R (tagPosition S a t)=(actualOrderRank S a t:ℝ):=by unfold R H A;linarith [rank t]
  have hfloor1:(y:ℝ)≤A:=Int.floor_le _
  have hfloor2:A<(y:ℝ)+1:=Int.lt_floor_add_one _
  have h1:|H (y+D)|≤2*b:=(show |H (y+D)|≤|H (y+D)-H y|+|H y| by have J:=abs_add_le (H (y+D)-H y) (H y);rw [sub_add_cancel] at J;exact J).trans (by
    have H0:=hLoc (y+D) (by change |y+D-y|≤D;rw [show y+D-y=D by ring,abs_of_pos hD])
    change |H (y+D)-H y|≤b at H0
    change |H y|≤b at hH
    linarith [add_le_add H0 hH])
  have h2:|H (y-D)|≤2*b:=(show |H (y-D)|≤|H (y-D)-H y|+|H y| by have J:=abs_add_le (H (y-D)-H y) (H y);rw [sub_add_cancel] at J;exact J).trans (by
    have H0:=hLoc (y-D) (by change |y-D-y|≤D;rw [show y-D-y= -D by ring,abs_neg,abs_of_pos hD])
    change |H (y-D)-H y|≤b at H0
    change |H y|≤b at hH
    linarith [add_le_add H0 hH])
  have hlower:b<R (y+D):=by
    unfold R
    push_cast
    have h3:=mul_lt_mul_of_pos_left (show (D:ℝ)-1<(y:ℝ)+(D:ℝ)-A by linarith) hρ
    linarith [(abs_le.mp h1).2]
  have hupper:R (y-D)< -b:=by
    unfold R
    push_cast
    have h3:=mul_le_mul_of_nonneg_left (show (y:ℝ)-(D:ℝ)-A≤ -(D:ℝ) by linarith) hρ.le
    linarith [(abs_le.mp h2).1]
  have hP:tagPosition S a t<y+D:=by
    by_contra! h
    have Hz:=mono t h
    change R (y+D)≤R (tagPosition S a t) at Hz
    rw [htag] at Hz
    linarith [(abs_le.mp hR).2]
  have hM:y-D<tagPosition S a t:=by
    by_contra! h
    have Hz:=mono t h
    change R (tagPosition S a t)≤R (y-D) at Hz
    rw [htag] at Hz
    linarith [(abs_le.mp hR).1]
  change |tagPosition S a t-y|≤D
  rw [abs_le]
  omega
#print axioms heightRankLevel_mono
#print axioms heightRankInversionAE
end
end ASEP1D
