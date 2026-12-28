import OseenActualGradientIntegral
open Real Set Filter
noncomputable section
namespace OseenRecovery

def LocalLipAt {E F:Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] (f:E→F) (x:E) :=
  ∃ K:NNReal, ∃ s∈nhds x,LipschitzOnWith K f s

theorem localLipCongr {E F:Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {f g:E→F} {x:E}
    (h:LocalLipAt f x) (he:g=ᶠ[nhds x] f) : LocalLipAt g x := by
  obtain ⟨K,s,hs,hK⟩:=h
  refine ⟨K,s∩{y|g y=f y},inter_mem hs he, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  rw [ha.2,hb.2]
  exact hK.dist_le_mul a ha.1 b hb.1

theorem localLipAtContDiff {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f:E→F} {x:E} (h:ContDiffAt ℝ 1 f x) : LocalLipAt f x :=
  h.exists_lipschitzOnWith

theorem localLipIfLe (f g:ℝ→ℝ) (a x:ℝ) (hf:LocalLipAt f x) (hg:LocalLipAt g x)
    (he:f a=g a) : LocalLipAt (fun t=>if t≤a then f t else g t) x := by
  by_cases hlt:x<a
  · apply localLipCongr hf
    filter_upwards [Iio_mem_nhds hlt] with t ht
    simp [(show t<a from ht).le]
  by_cases hgt:a<x
  · apply localLipCongr hg
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    simp [not_le.mpr (show a<t from ht)]
  have hx:x=a := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
  subst x
  obtain ⟨K,s,hs,hK⟩:=hf
  obtain ⟨L,u,hu,hL⟩:=hg
  have ha:s∩u∈nhds a := inter_mem hs hu
  refine ⟨K+L,s∩u,ha,LipschitzOnWith.of_dist_le_mul ?_⟩
  have hs0:a∈s:=mem_of_mem_nhds hs
  have hu0:a∈u:=mem_of_mem_nhds hu
  intro b hb c hc
  by_cases hb':b≤a <;> by_cases hc':c≤a
  · simp only [hb',hc',if_true,NNReal.coe_add]
    exact (hK.dist_le_mul b hb.1 c hc.1).trans (mul_le_mul_of_nonneg_right (by linarith only [K.coe_nonneg,L.coe_nonneg]) dist_nonneg)
  · simp only [hb',hc',if_true,if_false,NNReal.coe_add]
    calc
      _ ≤ dist (f b) (f a)+dist (f a) (g c) := dist_triangle _ _ _
      _ ≤ (K:ℝ)*dist b a+(L:ℝ)*dist a c := by rw [he]; exact add_le_add (by rw [←he]; exact hK.dist_le_mul b hb.1 a hs0) (hL.dist_le_mul a hu0 c hc.2)
      _ ≤ ((K:ℝ)+(L:ℝ))*dist b c := by rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hb'),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hc')),abs_of_nonpos (sub_nonpos.mpr (hb'.trans (le_of_not_ge hc')))]; nlinarith only [mul_nonneg K.coe_nonneg (sub_nonneg.mpr (le_of_not_ge hc')),mul_nonneg L.coe_nonneg (sub_nonneg.mpr hb')]
  · simp only [hb',hc',if_true,if_false,NNReal.coe_add]
    calc
      _ ≤ dist (g b) (g a)+dist (g a) (f c) := dist_triangle _ _ _
      _ ≤ (L:ℝ)*dist b a+(K:ℝ)*dist a c := by rw [←he]; exact add_le_add (by rw [he]; exact hL.dist_le_mul b hb.2 a hu0) (hK.dist_le_mul a hs0 c hc.1)
      _ ≤ ((K:ℝ)+(L:ℝ))*dist b c := by rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hb')),abs_of_nonneg (sub_nonneg.mpr hc'),abs_of_nonneg (sub_nonneg.mpr (hc'.trans (le_of_not_ge hb')))]; nlinarith only [mul_nonneg K.coe_nonneg (sub_nonneg.mpr (le_of_not_ge hb')),mul_nonneg L.coe_nonneg (sub_nonneg.mpr hc')]
  · simp only [hb',hc',if_false,NNReal.coe_add]
    exact (hL.dist_le_mul b hb.2 c hc.2).trans (mul_le_mul_of_nonneg_right (by linarith only [K.coe_nonneg,L.coe_nonneg]) dist_nonneg)

theorem localLipIfLt (f g:ℝ→ℝ) (a x:ℝ) (hf:LocalLipAt f x) (hg:LocalLipAt g x)
    (he:f a=g a) : LocalLipAt (fun t=>if t<a then f t else g t) x := by
  have h:=localLipIfLe f g a x hf hg he
  apply localLipCongr h
  apply Filter.Eventually.of_forall
  intro t
  by_cases ht:t=a
  · subst t; simp [he]
  · by_cases hlt:t<a
    · simp [hlt,hlt.le]
    · simp [hlt,not_le.mpr (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm ht))]

theorem taper_localLip (l0 l r r0:ℝ) (h1:l0<l) (h2:l<r) (h3:r<r0) (x:ℝ) : LocalLipAt (taper l0 l r r0) x := by
  have hl : l-l0≠0 := sub_ne_zero.mpr h1.ne'
  have hr : r0-r≠0 := sub_ne_zero.mpr h3.ne'
  unfold taper
  apply localLipIfLe _ _ _ _ (localLipAtContDiff (by fun_prop))
  · apply localLipIfLt _ _ _ _ (localLipAtContDiff (by fun_prop))
    · apply localLipIfLe _ _ _ _ (localLipAtContDiff (by fun_prop))
      · apply localLipIfLt _ _ _ _ (localLipAtContDiff (by fun_prop)) (localLipAtContDiff (by fun_prop))
        simp
      · simp [h3,hr]
    · simp [hl,h2.le]
  · simp [h1]


theorem scheduleA_localLip (T:ℝ) (hT:32<T) (x:ℝ) : LocalLipAt (scheduleA T) x := by
  unfold scheduleA
  apply localLipIfLe _ _ _ _ (localLipAtContDiff (by fun_prop))
  · apply localLipIfLe _ _ _ _ (localLipAtContDiff (by unfold firstA; fun_prop))
    · apply localLipIfLe _ _ _ _ (localLipAtContDiff (by unfold middleA; fun_prop)) (localLipAtContDiff (by fun_prop))
      simp [middleA]
    · simp [firstA,middleA,hT.le]
  · simp [firstA]

theorem scheduleB_localLip (T γ:ℝ) (hT:32<T) (hγ:0<γ) (x:ℝ) : LocalLipAt (scheduleB T γ) x := by
  unfold scheduleB
  apply localLipIfLe _ _ _ _ (localLipAtContDiff (by fun_prop))
  · apply localLipIfLe _ _ _ _ (localLipAtContDiff (by unfold firstB firstA; fun_prop))
    · apply localLipIfLe _ _ _ _ (localLipAtContDiff (by unfold middleB middleA; fun_prop))
      · apply localLipIfLe _ _ _ _ (localLipAtContDiff (by unfold transitionB; fun_prop)) (localLipAtContDiff (by fun_prop))
        unfold transitionB; field_simp [hγ.ne'] <;> ring
      · simp [middleB,middleA,transitionB,show T≤T+γ by linarith] <;> norm_num
    · simp [firstB,firstA,middleB,middleA,hT.le]
  · simp [firstB,firstA]


#print axioms localLipIfLe
#print axioms taper_localLip
#print axioms scheduleA_localLip
#print axioms scheduleB_localLip
end OseenRecovery
