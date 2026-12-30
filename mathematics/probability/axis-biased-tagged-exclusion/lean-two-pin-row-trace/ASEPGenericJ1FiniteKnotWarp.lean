import ASEPGenericJ1PseudoMetric
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1Hat (a R x:ℝ):ℝ:=max 0 (1-|x-a|/R)
theorem asepJ1HatBounds (a R x:ℝ)(hR:0<R):0≤asepJ1Hat a R x∧asepJ1Hat a R x≤1:=by
  unfold asepJ1Hat
  exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg (x-a)) hR.le])⟩
theorem asepJ1HatSupport (a R x:ℝ)(hR:0<R)(h: R≤|x-a|):asepJ1Hat a R x=0:=by
  unfold asepJ1Hat
  exact max_eq_left (by linarith [(le_div_iff₀ hR).2 (show 1*R≤|x-a| by simpa using h)])
theorem asepJ1HatLipschitz (a R x y:ℝ)(hR:0<R):|asepJ1Hat a R x-asepJ1Hat a R y|≤|x-y|/R:=by
  let u:=1-|x-a|/R
  let v:=1-|y-a|/R
  have H:|u-v|≤|x-y|/R:=by
    have h:=abs_abs_sub_abs_le_abs_sub (x-a) (y-a)
    rw [show x-a-(y-a)=x-y by ring] at h
    unfold u v
    rw [show 1-|x-a|/R-(1-|y-a|/R)=-( (|x-a|-|y-a|)/R ) by ring,abs_neg,abs_div,abs_of_pos hR]
    exact div_le_div_of_nonneg_right h hR.le
  change |max 0 u-max 0 v|≤_
  apply le_trans _ H
  by_cases hu:0≤u <;> by_cases hv:0≤v
  · rw [max_eq_right hu,max_eq_right hv]
  · rw [max_eq_right hu,max_eq_left (le_of_not_ge hv),sub_zero,abs_of_nonneg hu,abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left (le_of_not_ge hu),max_eq_right hv,zero_sub,abs_neg,abs_of_nonneg hv,abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left (le_of_not_ge hu),max_eq_left (le_of_not_ge hv),sub_self,abs_zero]
    exact abs_nonneg _
def asepJ1KnotWarpReal (S:Finset ℝ)(δ:ℝ→ℝ)(R x:ℝ):ℝ:=x+∑a∈S,δ a*asepJ1Hat a R x
theorem asepJ1KnotWarpShift (S:Finset ℝ)(δ:ℝ→ℝ)(R h x:ℝ)(hR:0<R)(hh:0≤h)(hδ:∀a∈S,|δ a|≤h):
    |asepJ1KnotWarpReal S δ R x-x|≤(S.card:ℝ)*h:=by
  unfold asepJ1KnotWarpReal
  rw [add_sub_cancel_left]
  calc
    _≤∑a∈S,|δ a*asepJ1Hat a R x|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑a∈S,h:=Finset.sum_le_sum (fun a ha=>by rw [abs_mul,abs_of_nonneg (asepJ1HatBounds a R x hR).1];nlinarith [mul_le_mul (hδ a ha) (asepJ1HatBounds a R x hR).2 (asepJ1HatBounds a R x hR).1 hh])
    _=_:=by simp [nsmul_eq_mul]
theorem asepJ1KnotWarpStrictMono (S:Finset ℝ)(δ:ℝ→ℝ)(R h:ℝ)(hR:0<R)(hh:0≤h)(hδ:∀a∈S,|δ a|≤h)
    (hsmall:(S.card:ℝ)*h/R<1):StrictMono (asepJ1KnotWarpReal S δ R):=by
  intro x y hxy
  have H:|(∑a∈S,δ a*asepJ1Hat a R y)-(∑a∈S,δ a*asepJ1Hat a R x)|≤((S.card:ℝ)*h/R)*(y-x):=by
    rw [←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    calc
      _≤∑a∈S,|δ a*(asepJ1Hat a R y-asepJ1Hat a R x)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑a∈S,h*((y-x)/R):=Finset.sum_le_sum (fun a ha=>by
        rw [abs_mul]
        exact mul_le_mul (hδ a ha) (by simpa [abs_of_pos (sub_pos.mpr hxy)] using asepJ1HatLipschitz a R y x hR) (abs_nonneg _) hh)
      _=_:=by simp [nsmul_eq_mul];ring
  have hH: ((S.card:ℝ)*h/R)*(y-x)<y-x:=mul_lt_of_lt_one_left (sub_pos.mpr hxy) hsmall
  unfold asepJ1KnotWarpReal
  linarith [neg_abs_le ((∑a∈S,δ a*asepJ1Hat a R y)-(∑a∈S,δ a*asepJ1Hat a R x))]
theorem asepJ1KnotWarpIso (S:Finset ℝ)(δ:ℝ→ℝ)(R h:ℝ)(hR:0<R)(hh:0≤h)(hδ:∀a∈S,|δ a|≤h)
    (hsmall:(S.card:ℝ)*h/R<1)(hinter:∀a∈S,R≤a∧a≤1-R)
    (hsep:∀a∈S,∀b∈S,a≠b→R≤|a-b|):
    ∃l:ASEPJ1TimeChange,(∀t:ASEPBrownianInterval,|(l t:ℝ)-(t:ℝ)|≤(S.card:ℝ)*h)∧
      (∀a:ASEPBrownianInterval,a.val∈S→(l a:ℝ)=a.val+δ a.val):=by
  let f:=asepJ1KnotWarpReal S δ R
  have hf:Continuous f:=by unfold f asepJ1KnotWarpReal asepJ1Hat;fun_prop
  have hm:StrictMono f:=asepJ1KnotWarpStrictMono S δ R h hR hh hδ hsmall
  have h0:f 0=0:=by
    unfold f asepJ1KnotWarpReal
    have H(a:ℝ)(ha:a∈S):asepJ1Hat a R 0=0:=asepJ1HatSupport a R 0 hR (by rw [zero_sub,abs_neg,abs_of_nonneg ((hR.le).trans (hinter a ha).1)];exact (hinter a ha).1)
    have HZ:(∑a∈S,δ a*asepJ1Hat a R 0)=0:=Finset.sum_eq_zero fun a ha=>by rw [H a ha,mul_zero]
    simp [HZ]
  have h1:f 1=1:=by
    unfold f asepJ1KnotWarpReal
    have H(a:ℝ)(ha:a∈S):asepJ1Hat a R 1=0:=asepJ1HatSupport a R 1 hR (by rw [abs_of_nonneg (by linarith [(hinter a ha).2])];linarith [(hinter a ha).2])
    have HZ:(∑a∈S,δ a*asepJ1Hat a R 1)=0:=Finset.sum_eq_zero fun a ha=>by rw [H a ha,mul_zero]
    simp [HZ]
  let g:ASEPBrownianInterval→ASEPBrownianInterval:=fun t=>⟨f t.val,⟨h0 ▸ hm.monotone t.property.1,h1 ▸ hm.monotone t.property.2⟩⟩
  have hg:StrictMono g:=fun a b hab=>hm hab
  have hsur:Function.Surjective g:=by
    intro t
    obtain ⟨x,hx,hfx⟩:∃x∈Set.Icc (0:ℝ) 1,f x=t.val:=intermediate_value_Icc (by norm_num: (0:ℝ)≤1) hf.continuousOn (by rw [h0,h1];exact t.property)
    exact ⟨⟨x,hx⟩,Subtype.ext hfx⟩
  let l:=hg.orderIsoOfSurjective g hsur
  refine ⟨l,?_,?_⟩
  · intro t;exact asepJ1KnotWarpShift S δ R h t.val hR hh hδ
  · intro a ha
    change f a.val=a.val+δ a.val
    unfold f asepJ1KnotWarpReal
    rw [Finset.sum_eq_single a.val]
    · simp [asepJ1Hat]
    · intro b hb hne
      rw [asepJ1HatSupport b R a.val hR (hsep a.val ha b hb (Ne.symm hne)),mul_zero]
    · exact fun hn=>False.elim (hn ha)
#print axioms asepJ1HatBounds
#print axioms asepJ1HatSupport
#print axioms asepJ1HatLipschitz
#print axioms asepJ1KnotWarpShift
#print axioms asepJ1KnotWarpStrictMono
#print axioms asepJ1KnotWarpIso
end
end ASEPTwoPin
