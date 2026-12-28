import ASEPActualPalmInvariantSupMean
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmInfiniteSupSemigroupNatTime (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (k:ℕ):
    actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp ((k:ℝ)*t) (by positivity)=
      (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht)^k:=by
  induction k with
  | zero=>simpa only [Nat.cast_zero,zero_mul,pow_zero] using actualPalmInfiniteSupSemigroupZero ρ hρ hρ1 p hp
  | succ k ih=>
    have he:((k+1:ℕ):ℝ)*t=(k:ℝ)*t+t:=by push_cast;ring
    simp only [he]
    rw [actualPalmInfiniteSupSemigroupAdd ρ hρ hρ1 p hp _ _ (by positivity) ht,ih,pow_succ]

theorem actualPalmSupMeanInvariant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    actualPalmSupMean ρ hρ hρ1 (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht F)=actualPalmSupMean ρ hρ hρ1 F:=by
  let C:=8*(∑i:Fin 4,p i)
  have hC:0≤C:=by unfold C;exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  obtain ⟨k,hk⟩:=exists_nat_gt (C*t+1)
  have hkpos:0<(k:ℝ):=by nlinarith
  let u:=t/(k:ℝ)
  have hu:0≤u:=div_nonneg ht hkpos.le
  have hsmall:C*u<1:=by unfold u;rw [←mul_div_assoc,div_lt_one hkpos];linarith
  let T:=actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp u hu
  have he:((k:ℝ)*u)=t:=by unfold u;field_simp
  have hT:actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht=T^k:=by
    simpa only [he] using actualPalmInfiniteSupSemigroupNatTime ρ hρ hρ1 p hp u hu k
  rw [hT]
  have hpow:∀j:ℕ,actualPalmSupMean ρ hρ hρ1 ((T^j) F)=actualPalmSupMean ρ hρ hρ1 F:=by
    intro j
    induction j with
    | zero=>rfl
    | succ j ih=>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact (actualPalmSupMeanSmall ρ hρ hρ1 p hp u hu hsmall _).trans ih
  exact hpow k

#print axioms actualPalmInfiniteSupSemigroupNatTime
#print axioms actualPalmSupMeanInvariant
end
end ASEPTwoPin
