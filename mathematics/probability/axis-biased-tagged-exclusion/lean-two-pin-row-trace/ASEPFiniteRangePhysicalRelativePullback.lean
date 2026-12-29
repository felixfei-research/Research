import ASEPFiniteRangeSwapWordExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeRelativePullback (a b:Site) (π:Equiv.Perm Site) (x:Site):Site:=
  squeezeSite (π (b+unSqueezeSite x)-a)

theorem asepFiniteRangeRelativePullbackNonzero (a b:Site) (π:Equiv.Perm Site) (hπ:π b=a) (x:Site):
    π (b+unSqueezeSite x)-a≠0:=by
  intro hz
  have H:=sub_eq_zero.mp hz
  rw [←hπ] at H
  have h:=π.injective H
  exact asepUnSqueezeNonzero x (add_left_cancel (show b+unSqueezeSite x=b+0 by simpa using h))

theorem asepFiniteRangeRelativePullbackComp (a b c:Site) (π σ:Equiv.Perm Site)
    (hπ:π b=a) (hσ:σ c=b) (x:Site):
    asepFiniteRangeRelativePullback a b π (asepFiniteRangeRelativePullback b c σ x)=
      asepFiniteRangeRelativePullback a c (π*σ) x:=by
  unfold asepFiniteRangeRelativePullback
  rw [unSqueeze_squeeze _ (asepFiniteRangeRelativePullbackNonzero b c σ hσ x)]
  change squeezeSite (π (b+(σ (c+unSqueezeSite x)-b))-a)=squeezeSite (π (σ (c+unSqueezeSite x))-a)
  rw [show b+(σ (c+unSqueezeSite x)-b)=σ (c+unSqueezeSite x) by abel]

theorem asepFiniteRangeRelativePullbackIdentity (a:Site) (x:Site):
    asepFiniteRangeRelativePullback a a 1 x=x:=by
  unfold asepFiniteRangeRelativePullback
  change squeezeSite (a+unSqueezeSite x-a)=x
  rw [show a+unSqueezeSite x-a=unSqueezeSite x by abel,squeeze_unSqueeze]

theorem asepFiniteRangeRelativePullbackTag (a b:Site) (hab:a≠b) (x:Site):
    asepFiniteRangeRelativePullback a b (Equiv.swap a b) x=
      asepFiniteRangePalmEquiv (b-a) x:=by
  have hz:b-a≠0:=sub_ne_zero.mpr hab.symm
  unfold asepFiniteRangeRelativePullback asepFiniteRangePalmEquiv
  rw [dif_pos hz]
  change squeezeSite (Equiv.swap a b (b+unSqueezeSite x)-a)=squeezeSite (physicalPalmSiteShift (b-a) (unSqueezeSite x))
  congr 1
  let y:=unSqueezeSite x
  have hy:y≠0:=asepUnSqueezeNonzero x
  change Equiv.swap a b (b+y)-a=physicalPalmSiteShift (b-a) y
  have hd:b+y≠b:=fun h=>hy (add_left_cancel (show b+y=b+0 by simpa using h))
  by_cases h:b+y=a
  · rw [h,Equiv.swap_apply_left]
    have hy':y=-(b-a):=by abel_nf;rw [←h];abel
    change b-a=(if y=-(b-a) then b-a else y+(b-a))
    rw [if_pos hy']
  · rw [Equiv.swap_apply_of_ne_of_ne h hd]
    have hy':y≠-(b-a):=by intro H;apply h;rw [H];abel
    change b+y-a=(if y=-(b-a) then b-a else y+(b-a))
    rw [if_neg hy']
    abel

theorem asepFiniteRangeRelativePullbackBulk (a u v:Site) (hu:u≠a) (hv:v≠a) (x:Site):
    asepFiniteRangeRelativePullback a a (Equiv.swap u v) x=
      Equiv.swap (squeezeSite (u-a)) (squeezeSite (v-a)) x:=by
  let y:=unSqueezeSite x
  have hy:y≠0:=asepUnSqueezeNonzero x
  have hu0:u-a≠0:=sub_ne_zero.mpr hu
  have hv0:v-a≠0:=sub_ne_zero.mpr hv
  unfold asepFiniteRangeRelativePullback
  change squeezeSite (Equiv.swap u v (a+y)-a)=Equiv.swap (squeezeSite (u-a)) (squeezeSite (v-a)) x
  by_cases h:a+y=u
  · rw [h,Equiv.swap_apply_left]
    have he:y=u-a:=by rw [←h];abel
    have he':x=squeezeSite (u-a):=by rw [←he,squeeze_unSqueeze]
    rw [he',Equiv.swap_apply_left]
  by_cases h':a+y=v
  · rw [h',Equiv.swap_apply_right]
    have he:y=v-a:=by rw [←h'];abel
    have he':x=squeezeSite (v-a):=by rw [←he,squeeze_unSqueeze]
    rw [he',Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne h h']
    have hu':x≠squeezeSite (u-a):=by
      intro H;have H1:=congrArg unSqueezeSite H
      rw [unSqueeze_squeeze _ hu0] at H1
      apply h;change a+y=u;change y=u-a at H1;rw [H1];abel
    have hv':x≠squeezeSite (v-a):=by
      intro H;have H1:=congrArg unSqueezeSite H
      rw [unSqueeze_squeeze _ hv0] at H1
      apply h';change a+y=v;change y=v-a at H1;rw [H1];abel
    rw [Equiv.swap_apply_of_ne_of_ne hu' hv',show a+y-a=y by abel]
    exact squeeze_unSqueeze x

#print axioms asepFiniteRangeRelativePullbackComp
#print axioms asepFiniteRangeRelativePullbackTag
#print axioms asepFiniteRangeRelativePullbackBulk
end
end ASEPTwoPin
