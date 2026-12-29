import ASEPFiniteRangeMarkedSmallSupportTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedTransitionCoordinateChangeBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D) (x:Site):
    asepFiniteRangeMarkedTransitionMeasure D p hp t ht u {z|z.1 x≠u.1 x}≤ENNReal.ofReal (32*(∑i∈D,p i)*t):=by
  let P:=∑i∈D,p i
  have hP:0≤P:=Finset.sum_nonneg fun i _=>hp i
  let A:Set (ASEPFiniteRangeMarkedState D):={z|z.1 x≠u.1 x}
  by_cases hs:16*P*t≤1/2
  · have hA:ASEPFiniteRangeMarkedCylinderSet D A:=by
      refine ⟨{x},fun η ξ c he=>?_⟩
      change η x≠u.1 x↔ξ x≠u.1 x
      rw [he x (Finset.mem_singleton_self x)]
    let F:=asepFiniteRangeMarkedSetIndicator D A hA
    let E:=asepFiniteRangeMarkedBoundedEval D u
    have HH:=Complex.continuous_re.continuousAt.tendsto.comp ((E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F))
    have he:((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u).re≤32*P*t:=by
      apply le_of_tendsto HH
      apply Eventually.of_forall
      intro n
      change (asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u).re≤_
      rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
      let S:=asepFiniteRangeArrowSquareCutoff n
      let f:ASEPFiniteRangeMarkedObservable D:=fun z=>if z.1 x≠u.1 x then 1 else 0
      have hF:(F.1:ASEPFiniteRangeMarkedObservable D)=f:=by funext z;rw [asepFiniteRangeMarkedSetIndicatorApply];by_cases h:z.1 x≠u.1 x <;> simp [A,f,h]
      rw [hF]
      have hf:asepFiniteRangeMarkedSupport D {x} f:=by
        intro η ξ c h;unfold f;change (if η x≠u.1 x then (1:ℂ) else 0)=if ξ x≠u.1 x then 1 else 0
        rw [h x (Finset.mem_singleton_self x)]
      have hM:∀c,‖f c‖≤1:=by intro c;unfold f;split_ifs <;> simp
      have hfu:f u=0:=by simp [f]
      have H:=asepFiniteRangeMarkedSmallSupportPoissonTaylorError D p hp S {x} (by simp) f hf 1 hM t ht hs u
      rw [hfu,sub_zero] at H
      have L:=asepFiniteRangeMarkedLocalGeneratorFactorialSup D p hp S 1 1 {x} (by simp) f hf 1 hM u
      have HL:‖asepFiniteRangeMarkedLocalGeneratorLinear D p S f u‖≤16*P:=by
        have H:‖asepFiniteRangeMarkedLocalGeneratorLinear D p S f u‖≤(8*P)*2:=by simpa [P,show (1:ℕ)+1=2 by decide,Nat.factorial_succ] using L
        linarith
      have hnorm:‖(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S f u‖≤t*(16*P):=by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left HL ht
      let a:=asepFiniteRangeMarkedArrowPoisson D p S f t u
      let b:ℂ:=(t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p S f u
      change a.re≤_
      calc
        a.re≤‖a‖:=Complex.re_le_norm _
        _=‖(a-b)+b‖:=by rw [sub_add_cancel]
        _≤‖a-b‖+‖b‖:=norm_add_le _ _
        _≤2*1*(16*P*t)^2+t*(16*P):=add_le_add H hnorm
        _≤_:=by
          have h0:0≤16*P*t:=by positivity
          nlinarith [mul_nonneg h0 (show 0≤1/2-16*P*t by linarith)]
    rw [asepFiniteRangeMarkedTransitionCylinder D p hp t ht u A hA]
    exact ENNReal.ofReal_le_ofReal he
  · haveI:=asepFiniteRangeMarkedTransitionProbability D p hp t ht u
    calc
      _≤(1:ENNReal):=by rw [←measure_univ (μ:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)];exact measure_mono (Set.subset_univ _)
      _≤_:=by rw [←ENNReal.ofReal_one];apply ENNReal.ofReal_le_ofReal;linarith

#print axioms asepFiniteRangeMarkedTransitionCoordinateChangeBound
end
end ASEPTwoPin
