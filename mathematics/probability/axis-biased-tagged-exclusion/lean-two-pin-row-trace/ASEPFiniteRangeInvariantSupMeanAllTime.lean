import ASEPFiniteRangeInvariantSupMean
import ASEPActualPalmInvariantSupMeanAllTime
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeInfiniteSupSemigroupZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i):
    asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp 0 le_rfl=1:=by
  apply ContinuousLinearMap.ext
  intro F
  apply Subtype.ext
  have h:=asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp 0 le_rfl F
  have he:∀n:ℕ,asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) 0 F=(F:ActualPalmBoundedObservable):=by
    intro n
    rw [show (0:ℝ)=((0:ℕ):ℝ)*1 by norm_num,asepFiniteRangeBoundedFiniteSemigroupNatTime,pow_zero,ContinuousLinearMap.one_apply]
  simp only [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem asepFiniteRangeInfiniteSupSemigroupNatTime (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (k:ℕ):
    asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp ((k:ℝ)*t) (by positivity)=
      (asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht)^k:=by
  induction k with
  | zero=>simpa only [Nat.cast_zero,zero_mul,pow_zero] using asepFiniteRangeInfiniteSupSemigroupZero ρ hρ hρ1 D p hp
  | succ k ih=>
    have he:((k+1:ℕ):ℝ)*t=(k:ℝ)*t+t:=by push_cast;ring
    simp only [he]
    rw [asepFiniteRangeInfiniteSupSemigroupAdd ρ hρ hρ1 D p hp _ _ (by positivity) ht,ih,pow_succ]

theorem asepFiniteRangeSupMeanInvariant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    actualPalmSupMean ρ hρ hρ1 (asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht F)=actualPalmSupMean ρ hρ hρ1 F:=by
  let C:=8*(∑i∈D,p i)
  have hC:0≤C:=by unfold C;exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  obtain ⟨k,hk⟩:=exists_nat_gt (C*t+1)
  have hkpos:0<(k:ℝ):=by nlinarith
  let u:=t/(k:ℝ)
  have hu:0≤u:=div_nonneg ht hkpos.le
  have hsmall:C*u<1:=by unfold u;rw [←mul_div_assoc,div_lt_one hkpos];linarith
  let T:=asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp u hu
  have he:((k:ℝ)*u)=t:=by unfold u;field_simp
  have hT:asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht=T^k:=by
    simpa only [he] using asepFiniteRangeInfiniteSupSemigroupNatTime ρ hρ hρ1 D p hp u hu k
  rw [hT]
  have hpow:∀j:ℕ,actualPalmSupMean ρ hρ hρ1 ((T^j) F)=actualPalmSupMean ρ hρ hρ1 F:=by
    intro j
    induction j with
    | zero=>rfl
    | succ j ih=>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact (asepFiniteRangeSupMeanSmall ρ hρ hρ1 D hD p hp u hu hsmall _).trans ih
  exact hpow k

#print axioms asepFiniteRangeInfiniteSupSemigroupNatTime
#print axioms asepFiniteRangeSupMeanInvariant
end
end ASEPTwoPin
