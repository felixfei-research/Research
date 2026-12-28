import ASEPActualPalmCylinderPhysicalOperator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1800000

theorem actualBernoulliComplexCrossParseval {ι:Type*} [Fintype ι] (ρ s:ℝ)
    (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (c d:(ι→Bool)→ℂ):
    (∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
      star (∑m:ι→Bool,c m*(actualBernoulliProductBasis ρ s m a:ℂ))*
      (∑k:ι→Bool,d k*(actualBernoulliProductBasis ρ s k a:ℂ)))=
      ∑m:ι→Bool,star (c m)*d m:=by
  calc
    _=∑a:ι→Bool,∑m:ι→Bool,∑k:ι→Bool,star (c m)*d k*
      ((actualBernoulliProductWeight ρ a:ℂ)*(actualBernoulliProductBasis ρ s m a:ℂ)*(actualBernoulliProductBasis ρ s k a:ℂ)):=by
      apply Finset.sum_congr rfl;intro a _
      simp only [Complex.star_def,map_sum,map_mul,Complex.conj_ofReal]
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro m _
      apply Finset.sum_congr rfl;intro k _;ring
    _=∑m:ι→Bool,∑k:ι→Bool,star (c m)*d k*
      (∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*(actualBernoulliProductBasis ρ s m a:ℂ)*(actualBernoulliProductBasis ρ s k a:ℂ)):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro m _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro k _
      rw [Finset.mul_sum]
    _=∑m:ι→Bool,∑k:ι→Bool,star (c m)*d k*(if m=k then 1 else 0):=by
      apply Finset.sum_congr rfl;intro m _
      apply Finset.sum_congr rfl;intro k _
      congr 1
      have h:=actualBernoulliProductBasis_orthonormal ρ s hs hχ m k
      by_cases hm:m=k
      · rw [if_pos hm] at h ⊢
        exact_mod_cast h
      · rw [if_neg hm] at h ⊢
        exact_mod_cast h
    _=_:=by
      apply Finset.sum_congr rfl;intro m _
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ h;simp [Ne.symm h]
      · simp

def actualCylinderPhysicalInner (ρ s:ℝ) (V:Finset Site) (u v:Finset Site→ℂ):ℂ:=
  ∑a:({z:Site//z∈V})→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
    star (actualCylinderEval ρ s V u (actualCylinderMaskExtend V a))*
    actualCylinderEval ρ s V v (actualCylinderMaskExtend V a)

theorem actualCylinderPhysicalInnerExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (u v:Finset Site→ℂ) (hV:∀B,¬B⊆V→v B=0):
    actualCylinderPhysicalInner ρ s V u v=actualCylinderCoefficientInner u v:=by
  unfold actualCylinderPhysicalInner
  have he (g:Finset Site→ℂ) (a:({z:Site//z∈V})→Bool):
      actualCylinderEval ρ s V g (actualCylinderMaskExtend V a)=
        ∑m:({z:Site//z∈V})→Bool,g (actualSpectatorMaskCloud V m)*(actualBernoulliProductBasis ρ s m a:ℂ):=by
    rw [actualCylinderEvalMask]
    have h:(fun x:{z:Site//z∈V}=>actualCylinderMaskExtend V a x.val)=a:=by
      funext x;simp [actualCylinderMaskExtend,x.property]
    rw [h]
  simp_rw [he]
  have h:=@actualBernoulliComplexCrossParseval {z:Site//z∈V} (Finset.Subtype.fintype V) ρ s hs hχ
    (fun m=>u (actualSpectatorMaskCloud V m)) (fun m=>v (actualSpectatorMaskCloud V m))
  have he':(∑a:({z:Site//z∈V})→Bool,(actualBernoulliProductWeight ρ a:ℂ)*
    star (∑m:({z:Site//z∈V})→Bool,u (actualSpectatorMaskCloud V m)*(actualBernoulliProductBasis ρ s m a:ℂ))*
    (∑k:({z:Site//z∈V})→Bool,v (actualSpectatorMaskCloud V k)*(actualBernoulliProductBasis ρ s k a:ℂ)))=
      ∑m:({z:Site//z∈V})→Bool,star (u (actualSpectatorMaskCloud V m))*v (actualSpectatorMaskCloud V m):=by
    convert h using 1
    · apply Finset.sum_congr
      · ext a;simp
      · intro a _
        congr 1 <;> congr 1 <;> first | rfl | (ext m;simp) | (apply congrArg (star:ℂ→ℂ); apply Finset.sum_congr <;> first | (ext m;simp) | (intros;rfl)) | (apply Finset.sum_congr <;> first | (ext m;simp) | (intros;rfl))
    · apply Finset.sum_congr
      · ext m;simp
      · intros;rfl
  rw [he',actualCylinderCoefficientInnerFiniteRight V u v hV]
  apply Finset.sum_bij (fun m _=>actualSpectatorMaskCloud V m)
  · intro m _;exact Finset.mem_powerset.2 (actualSpectatorMaskCloud_subset V m)
  · intro m _ k _ h;apply (actualSpectatorCloudEquiv V).injective;exact Subtype.ext h
  · intro B hB
    refine ⟨(actualSpectatorCloudEquiv V).symm ⟨B,Finset.mem_powerset.mp hB⟩,Finset.mem_univ _,?_⟩
    exact congrArg Subtype.val ((actualSpectatorCloudEquiv V).apply_symm_apply ⟨B,Finset.mem_powerset.mp hB⟩)
  · intros;rfl

#print axioms actualBernoulliComplexCrossParseval
#print axioms actualCylinderPhysicalInnerExact
end
end ASEPTwoPin
