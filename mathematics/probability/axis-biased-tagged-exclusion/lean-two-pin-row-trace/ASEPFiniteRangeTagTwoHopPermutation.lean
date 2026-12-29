import ASEPFiniteRangePhysicalRelativePullback
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeTagHopBulkFirst (z w:Site):Equiv.Perm Site:=
  Equiv.swap (squeezeSite z) (squeezeSite (z+w))
def asepFiniteRangeTagHopBulkMiddle (z w:Site):Equiv.Perm Site:=
  Equiv.swap (squeezeSite (-z)) (squeezeSite w)
def asepFiniteRangeTagHopBulkLast (z w:Site):Equiv.Perm Site:=
  Equiv.swap (squeezeSite (-(z+w))) (squeezeSite (-w))

theorem asepFiniteRangeTagHopAbsoluteWord (z y:Site) (hz:z≠0) (hy:y≠0) (hzy:z≠y):
    Equiv.swap z y*Equiv.swap 0 z*Equiv.swap 0 y*Equiv.swap z y*Equiv.swap 0 z=Equiv.swap 0 y:=by
  let a:=Equiv.swap (0:Site) z
  let b:=Equiv.swap z y
  let c:=Equiv.swap (0:Site) y
  have ha:a*a=1:=Equiv.swap_mul_self _ _
  have hb:b*b=1:=Equiv.swap_mul_self _ _
  have hc:a*b*a=c:=actualSwapConjugation 0 z y hz.symm hzy hy.symm
  change b*a*c*b*a=c
  rw [←hc]
  calc
    _=b*(a*a)*b*a*b*a:=by simp only [mul_assoc]
    _=a*b*a:=by rw [ha,mul_one,hb,one_mul]

theorem asepFiniteRangeTagHopPermutation (z w:Site) (hz:z≠0) (hw:w≠0) (hy:z+w≠0) (x:Site):
    asepFiniteRangeTagHopBulkFirst z w (asepFiniteRangePalmEquiv z
      (asepFiniteRangeTagHopBulkMiddle z w (asepFiniteRangePalmEquiv w (asepFiniteRangeTagHopBulkLast z w x))))=
        asepFiniteRangePalmEquiv (z+w) x:=by
  let y:=z+w
  have hzy:z≠y:=fun h=>hw (add_left_cancel (show z+w=z+0 by simpa [y] using h.symm))
  let P1:=Equiv.swap z y
  let P2:=Equiv.swap (0:Site) z
  let P3:=Equiv.swap (0:Site) y
  let P4:=Equiv.swap z y
  let P5:=Equiv.swap (0:Site) z
  have h1:P1 0=0:=Equiv.swap_apply_of_ne_of_ne hz.symm hy.symm
  have h2:P2 z=0:=Equiv.swap_apply_right _ _
  have h3:P3 z=z:=Equiv.swap_apply_of_ne_of_ne hz hzy
  have h4:P4 y=z:=Equiv.swap_apply_right _ _
  have h5:P5 y=y:=Equiv.swap_apply_of_ne_of_ne hy hzy.symm
  have HB1(t:Site):asepFiniteRangeTagHopBulkFirst z w t=asepFiniteRangeRelativePullback 0 0 P1 t:=by
    simpa [asepFiniteRangeTagHopBulkFirst,P1,y] using (asepFiniteRangeRelativePullbackBulk 0 z y hz hy t).symm
  have HP2(t:Site):asepFiniteRangePalmEquiv z t=asepFiniteRangeRelativePullback 0 z P2 t:=by
    simpa [P2] using (asepFiniteRangeRelativePullbackTag 0 z hz.symm t).symm
  have HB3(t:Site):asepFiniteRangeTagHopBulkMiddle z w t=asepFiniteRangeRelativePullback z z P3 t:=by
    simpa [asepFiniteRangeTagHopBulkMiddle,P3,y] using (asepFiniteRangeRelativePullbackBulk z 0 y hz.symm hzy.symm t).symm
  have HP4(t:Site):asepFiniteRangePalmEquiv w t=asepFiniteRangeRelativePullback z y P4 t:=by
    simpa [P4,y] using (asepFiniteRangeRelativePullbackTag z y hzy t).symm
  have HB5(t:Site):asepFiniteRangeTagHopBulkLast z w t=asepFiniteRangeRelativePullback y y P5 t:=by
    have he:z-y=-w:=by dsimp [y];abel
    simpa [asepFiniteRangeTagHopBulkLast,P5,y,he] using (asepFiniteRangeRelativePullbackBulk y 0 z hy.symm hzy t).symm
  rw [HB1,HP2,HB3,HP4,HB5]
  rw [asepFiniteRangeRelativePullbackComp z y y P4 P5 h4 h5]
  have H45:(P4*P5) y=z:=by rw [Equiv.Perm.mul_apply,h5,h4]
  rw [asepFiniteRangeRelativePullbackComp z z y P3 (P4*P5) h3 H45]
  have H345:(P3*(P4*P5)) y=z:=by rw [Equiv.Perm.mul_apply,H45,h3]
  rw [asepFiniteRangeRelativePullbackComp 0 z y P2 (P3*(P4*P5)) h2 H345]
  have H2345:(P2*(P3*(P4*P5))) y=0:=by rw [Equiv.Perm.mul_apply,H345,h2]
  rw [asepFiniteRangeRelativePullbackComp 0 0 y P1 (P2*(P3*(P4*P5))) h1 H2345]
  have He:P1*(P2*(P3*(P4*P5)))=Equiv.swap 0 y:=by
    simpa [P1,P2,P3,P4,P5,mul_assoc] using asepFiniteRangeTagHopAbsoluteWord z y hz hy hzy
  rw [He,asepFiniteRangeRelativePullbackTag 0 y hy.symm]
  simp [y]

theorem asepFiniteRangeTagHopFirstVacancy (z w:Site):
    asepFiniteRangeTagHopBulkFirst z w (squeezeSite z)=squeezeSite (z+w):=Equiv.swap_apply_left _ _

theorem asepFiniteRangeTagHopSecondVacancy (z w:Site) (hz:z≠0):
    asepFiniteRangeTagHopBulkFirst z w (asepFiniteRangePalmEquiv z (asepFiniteRangeTagHopBulkMiddle z w (squeezeSite w)))=
      squeezeSite (z+w):=by
  rw [show asepFiniteRangeTagHopBulkMiddle z w (squeezeSite w)=squeezeSite (-z) from Equiv.swap_apply_right _ _,
      asepFiniteRangePalmEquivLanding z hz,asepFiniteRangeTagHopFirstVacancy]

#print axioms asepFiniteRangeTagHopAbsoluteWord
#print axioms asepFiniteRangeTagHopPermutation
#print axioms asepFiniteRangeTagHopSecondVacancy
end
end ASEPTwoPin
