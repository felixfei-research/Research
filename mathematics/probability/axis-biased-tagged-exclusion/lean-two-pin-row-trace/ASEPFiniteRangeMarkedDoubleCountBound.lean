import ASEPFiniteRangeMarkedJointCadlag
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeCountTotal (D:Finset Site) (c:ASEPFiniteRangeCountRegister D):ℕ:=∑i:{z:Site // z∈D},c i

theorem asepFiniteRangeMarkedArrowCountTotalLe (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeCountTotal D (asepFiniteRangeMarkedArrowUpdate D a u).2≤asepFiniteRangeCountTotal D u.2+1:=by
  unfold asepFiniteRangeCountTotal
  simp_rw [asepFiniteRangeMarkedArrowCount,Finset.sum_add_distrib]
  apply Nat.add_le_add_left
  calc
    _≤∑i:{z:Site // z∈D},(if a.1=i.val then 1 else 0):=Finset.sum_le_sum fun i _=>by
      split_ifs <;> simp_all
    _≤1:=by
      by_cases h:a.1∈D
      · let j:{z:Site // z∈D}:=⟨a.1,h⟩
        have he:∀i:{z:Site // z∈D},(if a.1=i.val then (1:ℕ) else 0)=if j=i then 1 else 0:=by
          intro i
          have H:a.1=i.val↔j=i:=by change j.val=i.val↔j=i;exact Subtype.ext_iff.symm
          by_cases hh:a.1=i.val
          · simp [hh,H.mp hh]
          · simp [hh,show ¬j=i from fun e=>hh (H.mpr e)]
        simp_rw [he]
        simp [eq_comm]
      · have he:∀i:{z:Site // z∈D},a.1≠i.val:=fun i e=>h (e ▸ i.property)
        simp [he]

theorem asepFiniteRangeMarkedTransitionDoubleCountBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (hsmall:(16*(∑i∈D,p i))*t≤1/2) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedTransitionMeasure D p hp t ht u {z|asepFiniteRangeCountTotal D u.2+2≤asepFiniteRangeCountTotal D z.2}≤
      ENNReal.ofReal (2*((16*(∑i∈D,p i))*t)^2):=by
  let A:Set (ASEPFiniteRangeMarkedState D):={z|asepFiniteRangeCountTotal D u.2+2≤asepFiniteRangeCountTotal D z.2}
  have hA:ASEPFiniteRangeMarkedCylinderSet D A:=⟨∅,fun _ _ _ _=>Iff.rfl⟩
  let F:=asepFiniteRangeMarkedSetIndicator D A hA
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have HH:=Complex.continuous_re.continuousAt.tendsto.comp ((E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F))
  have H:((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u).re≤2*((16*(∑i∈D,p i))*t)^2:=by
    apply le_of_tendsto HH
    apply Eventually.of_forall
    intro n
    change (asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u).re≤_
    rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
    let S:=asepFiniteRangeArrowSquareCutoff n
    let f:ASEPFiniteRangeMarkedObservable D:=fun z=>if asepFiniteRangeCountTotal D u.2+2≤asepFiniteRangeCountTotal D z.2 then 1 else 0
    have hF:(F.1:ASEPFiniteRangeMarkedObservable D)=f:=by
      funext z;rw [asepFiniteRangeMarkedSetIndicatorApply];by_cases h:asepFiniteRangeCountTotal D u.2+2≤asepFiniteRangeCountTotal D z.2 <;> simp [A,f,h]
    rw [hF]
    have hf:asepFiniteRangeMarkedSupport D ∅ f:=by intro η ξ c h;rfl
    have hM:∀c,‖f c‖≤1:=by intro c;unfold f;split_ifs <;> simp
    have h0:f u=0:=by simp [f]
    have hupdate:∀a:ASEPFiniteRangeArrowMark,f (asepFiniteRangeMarkedArrowUpdate D a u)=0:=by
      intro a
      have H:=asepFiniteRangeMarkedArrowCountTotalLe D a u
      have h':¬asepFiniteRangeCountTotal D u.2+2≤asepFiniteRangeCountTotal D (asepFiniteRangeMarkedArrowUpdate D a u).2:=by omega
      simp [f,h']
    have hgen:asepFiniteRangeMarkedLocalGeneratorLinear D p S f u=0:=by
      change asepFiniteRangeMarkedLocalGenerator D p S f u=0
      unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum
      simp [hupdate,h0]
    have H:=asepFiniteRangeMarkedSmallSupportPoissonTaylorError D p hp S ∅ (by simp) f hf 1 hM t ht hsmall u
    rw [h0,hgen,mul_zero,sub_zero,sub_zero] at H
    exact (Complex.re_le_norm _).trans (by simpa using H)
  rw [asepFiniteRangeMarkedTransitionCylinder D p hp t ht u A hA]
  exact ENNReal.ofReal_le_ofReal H

#print axioms asepFiniteRangeMarkedArrowCountTotalLe
#print axioms asepFiniteRangeMarkedTransitionDoubleCountBound
end
end ASEPTwoPin
