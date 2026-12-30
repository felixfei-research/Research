import ASEP1DAbsoluteMarkedUnmarkedSwap
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem absoluteMarkedTagPathSwap (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (u v:ℤ) (H:ReflTransGen (generatingEdge S p) u v):
    ∀η:ℤ→Bool,η u=true→η v=false→
      ReflTransGen (absoluteMarkedLegalStep S p) (u,η) (v,η ∘ Equiv.swap u v):=by
  induction H using Relation.ReflTransGen.head_induction_on with
  | refl=>intro η h1 h2;rw [h1] at h2;contradiction
  | @head x z h H ih=>
    intro η hx hv
    have hxy:x≠v:=by intro e;rw [e,hv] at hx;contradiction
    have hxz:x≠z:=h.1
    by_cases hzv:z=v
    · subst v;exact ReflTransGen.single (absoluteMarkedTagEdge S p x z η hx hv h)
    by_cases hz:η z=false
    · let η1:=η ∘ Equiv.swap x z
      have h1:=ReflTransGen.single (absoluteMarkedTagEdge S p x z η hx hz h)
      have hz1:η1 z=true:=by simp [η1,hx]
      have hv1:η1 v=false:=by simp [η1,Equiv.swap_apply_of_ne_of_ne hxy.symm (Ne.symm hzv),hv]
      have h2:=ih η1 hz1 hv1
      let η2:=η1 ∘ Equiv.swap z v
      have hv2:η2 v=true:=by simp [η2,hz1]
      have h3:=absoluteMarkedUnmarkedSwap S p hgen hdiv v x z hxy hzv η2 hv2
      have hP:η2 ∘ Equiv.swap x z=η ∘ Equiv.swap x v:=by
        ext j
        simp only [η2,η1,Function.comp_apply]
        congr 1
        have J:=Equiv.swap_mul_swap_mul_swap (x:=v) (y:=z) (z:=x) (Ne.symm hzv) hxy.symm
        rw [Equiv.swap_comm z x,Equiv.swap_comm v z] at J
        exact congrArg (fun e:Equiv.Perm ℤ=>e j) J
      rw [hP] at h3
      exact (h1.trans h2).trans h3
    · have hz1:η z=true:=by cases H:η z <;> simp_all
      let η1:=η ∘ Equiv.swap z v
      have h1:=absoluteMarkedUnmarkedSwap S p hgen hdiv x z v hxz.symm hxy.symm η hx
      have hx1:η1 x=true:=by simp [η1,Equiv.swap_apply_of_ne_of_ne hxz hxy,hx]
      have hz0:η1 z=false:=by simp [η1,hv]
      have hv1:η1 v=true:=by simp [η1,hz1]
      let η2:=η1 ∘ Equiv.swap x z
      have h2:=ReflTransGen.single (absoluteMarkedTagEdge S p x z η1 hx1 hz0 h)
      have hz2:η2 z=true:=by simp [η2,hx1]
      have hx2:η2 x=false:=by simp [η2,hz0]
      let η3:=η2 ∘ Equiv.swap x v
      have h3:=absoluteMarkedUnmarkedSwap S p hgen hdiv z x v hxz (Ne.symm hzv) η2 hz2
      have hz3:η3 z=true:=by simp [η3,Equiv.swap_apply_of_ne_of_ne hxz.symm hzv,hz2]
      have hv3:η3 v=false:=by simp [η3,hx2]
      let η4:=η3 ∘ Equiv.swap z v
      have h4:=ih η3 hz3 hv3
      have hv4:η4 v=true:=by simp [η4,hz3]
      have h5:=absoluteMarkedUnmarkedSwap S p hgen hdiv v x z hxy hzv η4 hv4
      have hP:η4 ∘ Equiv.swap x z=η ∘ Equiv.swap x v:=by
        ext j
        simp only [η4,η3,η2,η1,Function.comp_apply]
        congr 1
        by_cases hjx:j=x
        · subst j
          simp [Equiv.swap_apply_of_ne_of_ne,hxy,hxz,hzv,hxy.symm,hxz.symm,(Ne.symm hzv)]
        by_cases hjz:j=z
        · subst j
          simp [Equiv.swap_apply_of_ne_of_ne,hxy,hxz,hzv,hxy.symm,hxz.symm,(Ne.symm hzv)]
        by_cases hjv:j=v
        · subst j
          simp [Equiv.swap_apply_of_ne_of_ne,hxy,hxz,hzv,hxy.symm,hxz.symm,(Ne.symm hzv)]
        simp [Equiv.swap_apply_of_ne_of_ne,hjx,hjz,hjv]
      rw [hP] at h5
      exact (((h1.trans h2).trans h3).trans h4).trans h5
theorem absoluteMarkedTagSwap (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (u v:ℤ) (η:ℤ→Bool) (hu:η u=true) (hv:η v=false):
    ReflTransGen (absoluteMarkedLegalStep S p) (u,η) (v,η ∘ Equiv.swap u v):=
  absoluteMarkedTagPathSwap S p hgen hdiv u v (generatingEdge_connected S p hgen u v) η hu hv
#print axioms absoluteMarkedTagPathSwap
#print axioms absoluteMarkedTagSwap
end
end ASEP1D
