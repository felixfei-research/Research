import ASEP1DAbsoluteMarkedUniformUnmarked
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem absoluteMarkedTagPathSwap_uniform (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (u v:ℤ) (H:ReflTransGen (generatingEdge S p) u v):
    ∃B:ℤ,∃N:ℕ,0≤B∧∀η:ℤ→Bool,η u=true→η v=false→
      AbsoluteMarkedBounded S p B N (u,η) (v,η ∘ Equiv.swap u v):=by
  induction H using Relation.ReflTransGen.head_induction_on with
  | refl=>refine ⟨0,0,le_rfl,?_⟩;intro η h1 h2;rw [h1] at h2;contradiction
  | @head x z h H ih=>
    obtain ⟨B,N,hB,hN⟩:=ih
    have hxz:x≠z:=h.1
    let C:=max |x| |z|
    have hC:0≤C:=(abs_nonneg x).trans (le_max_left _ _)
    have edgeSwap (η:ℤ→Bool) (hx:η x=true) (hz:η z=false):
        AbsoluteMarkedBounded S p C 1 (x,η) (z,η ∘ Equiv.swap x z):=
      absoluteMarkedBounded_single S p C _ _ ⟨x,z,le_max_left _ _,le_max_right _ _,h,hx,hz,hx,by simp,rfl⟩
    by_cases hxy:x=v
    · subst v
      exact ⟨0,0,le_rfl,fun η hx hv=>by rw [hx] at hv;contradiction⟩
    by_cases hzv:z=v
    · subst v
      exact ⟨C,1,hC,edgeSwap⟩
    obtain ⟨B1,N1,hB1,hN1⟩:=absoluteMarkedUnmarkedSwap_uniform S p hgen hdiv x z v hxz.symm (Ne.symm hxy)
    obtain ⟨B2,N2,hB2,hN2⟩:=absoluteMarkedUnmarkedSwap_uniform S p hgen hdiv z x v hxz (Ne.symm hzv)
    obtain ⟨B3,N3,hB3,hN3⟩:=absoluteMarkedUnmarkedSwap_uniform S p hgen hdiv v x z hxy hzv
    let R:=max C (max B (max B1 (max B2 B3)))
    let L:=1+N+N1+N2+N3
    have hR:0≤R:=hC.trans (le_max_left _ _)
    have hRC:C≤R:=by unfold R;omega
    have hRB:B≤R:=by unfold R;omega
    have hR1:B1≤R:=by unfold R;omega
    have hR2:B2≤R:=by unfold R;omega
    have hR3:B3≤R:=by unfold R;omega
    refine ⟨R,L,hR,?_⟩
    intro η hx hv
    by_cases hz:η z=false
    · let η1:=η ∘ Equiv.swap x z
      have h1:=edgeSwap η hx hz
      have hz1:η1 z=true:=by simp [η1,hx]
      have hv1:η1 v=false:=by simp [η1,Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (Ne.symm hzv),hv]
      have h2:=hN η1 hz1 hv1
      let η2:=η1 ∘ Equiv.swap z v
      have hv2:η2 v=true:=by simp [η2,hz1]
      have h3:=hN3 η2 hv2
      have hP:η2 ∘ Equiv.swap x z=η ∘ Equiv.swap x v:=by
        ext j
        simp only [η2,η1,Function.comp_apply]
        congr 1
        have J:=Equiv.swap_mul_swap_mul_swap (x:=v) (y:=z) (z:=x) (Ne.symm hzv) (Ne.symm hxy)
        rw [Equiv.swap_comm z x,Equiv.swap_comm v z] at J
        exact congrArg (fun e:Equiv.Perm ℤ=>e j) J
      rw [hP] at h3
      have H1:=absoluteMarkedBounded_append S p (absoluteMarkedBounded_append S p h1 h2) h3
      exact absoluteMarkedBounded_widen S p (by unfold R;omega) (by unfold L;omega) H1
    · have hz1:η z=true:=by cases H:η z <;> simp_all
      let η1:=η ∘ Equiv.swap z v
      have h1:=hN1 η hx
      have hx1:η1 x=true:=by simp [η1,Equiv.swap_apply_of_ne_of_ne hxz hxy,hx]
      have hz0:η1 z=false:=by simp [η1,hv]
      have hv1:η1 v=true:=by simp [η1,hz1]
      let η2:=η1 ∘ Equiv.swap x z
      have h2:=edgeSwap η1 hx1 hz0
      have hz2:η2 z=true:=by simp [η2,hx1]
      have hx2:η2 x=false:=by simp [η2,hz0]
      let η3:=η2 ∘ Equiv.swap x v
      have h3:=hN2 η2 hz2
      have hz3:η3 z=true:=by simp [η3,Equiv.swap_apply_of_ne_of_ne hxz.symm hzv,hz2]
      have hv3:η3 v=false:=by simp [η3,hx2]
      let η4:=η3 ∘ Equiv.swap z v
      have h4:=hN η3 hz3 hv3
      have hv4:η4 v=true:=by simp [η4,hz3]
      have h5:=hN3 η4 hv4
      have hP:η4 ∘ Equiv.swap x z=η ∘ Equiv.swap x v:=by
        ext j
        simp only [η4,η3,η2,η1,Function.comp_apply]
        congr 1
        by_cases hjx:j=x
        · subst j
          simp [Equiv.swap_apply_of_ne_of_ne,hxy,hxz,hzv,(Ne.symm hxy),hxz.symm,(Ne.symm hzv)]
        by_cases hjz:j=z
        · subst j
          simp [Equiv.swap_apply_of_ne_of_ne,hxy,hxz,hzv,(Ne.symm hxy),hxz.symm,(Ne.symm hzv)]
        by_cases hjv:j=v
        · subst j
          simp [Equiv.swap_apply_of_ne_of_ne,hxy,hxz,hzv,(Ne.symm hxy),hxz.symm,(Ne.symm hzv)]
        simp [Equiv.swap_apply_of_ne_of_ne,hjx,hjz,hjv]
      rw [hP] at h5
      have H1:=absoluteMarkedBounded_append S p (absoluteMarkedBounded_append S p (absoluteMarkedBounded_append S p (absoluteMarkedBounded_append S p h1 h2) h3) h4) h5
      exact absoluteMarkedBounded_widen S p (by unfold R;omega) (by unfold L;omega) H1
theorem absoluteMarkedTagSwap_uniform (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (u v:ℤ):
    ∃B:ℤ,∃N:ℕ,0≤B∧∀η:ℤ→Bool,η u=true→η v=false→AbsoluteMarkedBounded S p B N (u,η) (v,η ∘ Equiv.swap u v):=
  absoluteMarkedTagPathSwap_uniform S p hgen hdiv u v (generatingEdge_connected S p hgen u v)
#print axioms absoluteMarkedTagPathSwap_uniform
#print axioms absoluteMarkedTagSwap_uniform
end
end ASEP1D
