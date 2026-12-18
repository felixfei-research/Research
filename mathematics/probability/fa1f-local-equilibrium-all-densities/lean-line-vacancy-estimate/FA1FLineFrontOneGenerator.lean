import FA1FLineCylinderLimit
import FA1FLineFrontCoordinates
import FA1FGeneralMarkedTest
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront

lemma absoluteLayout_continuous (w : ℤ) : Continuous (absoluteLayout w) := by
  apply continuous_pi
  intro j
  unfold absoluteLayout
  split
  · exact continuous_const
  · split
    · exact continuous_apply _
    · exact continuous_const

def lineInFrontFamily (f : LayoutObs) (w : ℤ) : FrontObs :=
  BoundedContinuousFunction.mkOfCompact ⟨fun ξ=> f (absoluteLayout w ξ),
    f.continuous.comp (absoluteLayout_continuous w)⟩

lemma lineInFrontFamily_norm (f : LayoutObs) (w : ℤ) : ‖lineInFrontFamily f w‖≤‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (fun ξ=>f.norm_coe_le_norm (absoluteLayout w ξ))

def lineInFiniteFront (f : LayoutObs) (N : ℕ) : FiniteMarkedObs N :=
  sampleMarkedFamily N (lineInFrontFamily f) (norm_nonneg f) (lineInFrontFamily_norm f)

@[simp] lemma lineInFiniteFront_apply (f : LayoutObs) (N : ℕ) (u : FiniteState N) (w : ℤ) :
    lineInFiniteFront f N (u,w) = f (absoluteLayout w (extendState N u)) := rfl

lemma absoluteLayout_truncate_ge (w : ℤ) (ξ : State) (N : ℕ) (j : ℤ) (h : w-(N:ℤ)≤j) :
    absoluteLayout w (extendState N (restrictState N ξ)) j = absoluteLayout w ξ j := by
  by_cases hw : j<w
  · rw [layout_eq_if_site_lt _ hw,layout_eq_if_site_lt _ hw]
    exact extend_restrict_eq ξ (by omega)
  · by_cases E : j=w
    · subst j; simp
    · exact (absoluteLayout_ahead _ _ _ (by omega)).trans (absoluteLayout_ahead _ _ _ (by omega)).symm

lemma lineInFiniteFront_push_apply (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K)
    (N : ℕ) (u : FiniteState N) (w : ℤ) (H : ∀ j∈K, w+1-(N:ℤ)≤j) :
    lineInFiniteFront f N (finiteMarkedAction (none,true) (u,w)) =
      f (refresh (w+1,true) (absoluteLayout w (extendState N u))) := by
  change f (absoluteLayout (w+1) (extendState N (restrictState N (push (extendState N u))))) = _
  rw [absoluteLayout_push_true]
  exact hK _ _ (fun j hj=>absoluteLayout_truncate_ge _ _ _ _ (H j hj))

lemma lineInFiniteFront_pop_apply (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K)
    (N : ℕ) (u : FiniteState N) (w : ℤ) (H : ∀ j∈K, w+1-(N:ℤ)≤j) :
    lineInFiniteFront f N (finiteMarkedAction (none,false) (u,w)) =
      f (refresh (w,false) (absoluteLayout w (extendState N u))) := by
  let ξ := extendState N u
  rw [absoluteLayout_pop_false]
  change f (absoluteLayout (w+(if ξ 0 then -1 else 0)) (extendState N (restrictState N (pop ξ)))) =
    f (if ξ 0 then absoluteLayout (w-1) (pop ξ) else absoluteLayout w ξ)
  by_cases E : ξ 0
  · simp only [E,if_true,←sub_eq_add_neg]
    exact hK _ _ (fun j hj=>absoluteLayout_truncate_ge _ _ _ _ (by have := H j hj; omega))
  · simp [E,pop,restrict_extend,ξ]

lemma lineInFiniteFront_interior_apply (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K)
    (N : ℕ) (u : FiniteState N) (w : ℤ) (i : Fin N) (b : Bool)
    (H : ∀ j∈K, w+1-(N:ℤ)≤j) :
    lineInFiniteFront f N (finiteMarkedAction (some i,b) (u,w)) =
      f (refresh (w-(i.val:ℤ)-1,b) (absoluteLayout w (extendState N u))) := by
  rw [absoluteLayout_behind_refresh]
  change f (absoluteLayout (w+0) (extendState N (restrictState N
    (legalRefresh (extendState N u) i.val b)))) = _
  rw [add_zero]
  exact hK _ _ (fun j hj=>absoluteLayout_truncate_ge _ _ _ _ (by have := H j hj; omega))

lemma physicalSiteGenerator_apply (S : Finset ℤ) (q : ℝ) (f : LayoutObs) (x : Layout) :
    physicalSiteGenerator S q f x =
      ∑ i ∈ S, (q*(f (refresh (i,true) x)-f x)+(1-q)*(f (refresh (i,false) x)-f x)) := by
  simp only [physicalSiteGenerator,ContinuousLinearMap.sum_apply,BoundedContinuousFunction.sum_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sub_apply,smul_eq_mul,layoutPullback_apply]

lemma fullMarkedGen_apply (N : ℕ) (q : ℝ) (f : FiniteMarkedObs N) (x : FiniteState N × ℤ) :
    fullMarkedGen N q f x =
      ∑ a : FrontAction N, proposalWeight q a.2 * (f (finiteMarkedAction a x)-f x) := by
  unfold fullMarkedGen
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sub_apply,smul_eq_mul,allMarkStep_apply]
  rw [mul_sub,Finset.mul_sum]
  have H (a : FrontAction N) : (N+1:ℝ)*actionLaw N q a=proposalWeight q a.2 := by
    unfold actionLaw
    field_simp
  simp_rw [←H,mul_sub,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,←Finset.sum_mul,actionLaw_sum,one_mul]

/-- Single generator actually evaluated in absolute line coordinates. At
an observation to the right of the truncated rear, masked relative
clocks and absolute physical line clocks agree, including the two
different proposal clocks at the tip. -/
theorem fullMarkedGen_lineInFiniteFront (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K)
    (N : ℕ) (q : ℝ) (u : FiniteState N) (w : ℤ) (H : ∀ j∈K, w+1-(N:ℤ)≤j) :
    fullMarkedGen N q (lineInFiniteFront f N) (u,w) =
      physicalSiteGenerator K q f (absoluteLayout w (extendState N u)) := by
  classical
  let eta := absoluteLayout w (extendState N u)
  let g (i : ℤ) :=
    q*(f (refresh (i,true) eta)-f eta)+(1-q)*(f (refresh (i,false) eta)-f eta)
  have hg (i : ℤ) (hi : i∉K) : g i=0 := by
    have e (b : Bool) : f (refresh (i,b) eta)=f eta := hK _ _
      (fun j hj=>by have E : j≠i := fun e=>hi (e ▸ hj); simp [refresh,E])
    simp [g,e]
  have hFar (i : ℤ) (hi : w+1 < i) : g i=0 := by
    dsimp [g,eta]
    rw [absoluteLayout_far_ahead_idle _ _ _ _ hi,absoluteLayout_far_ahead_idle _ _ _ _ hi]
    ring
  let E : Fin N ↪ ℤ := ⟨fun i=>w-(i.val:ℤ)-1,by intro i j H; change w-(i.val:ℤ)-1=w-(j.val:ℤ)-1 at H; apply Fin.ext; omega⟩
  have Hspan : (Finset.univ : Finset (Fin N)).map E = Finset.Ico (w-(N:ℤ)) w := by
    ext i
    rw [Finset.mem_map,Finset.mem_Ico]
    constructor
    · rintro ⟨j,_,rfl⟩
      change w-(N:ℤ) ≤ w-(j.val:ℤ)-1 ∧ w-(j.val:ℤ)-1 < w
      have := j.isLt
      omega
    · intro hi
      let j : Fin N := ⟨(w-i-1).toNat,by omega⟩
      refine ⟨j,Finset.mem_univ _,?_⟩
      change w-((w-i-1).toNat:ℤ)-1=i
      omega
  rw [fullMarkedGen_apply,physicalSiteGenerator_apply,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_bool,proposalWeight,if_true,Bool.false_eq_true,if_false,
    lineInFiniteFront_push_apply f K hK N u w H,lineInFiniteFront_pop_apply f K hK N u w H,
    lineInFiniteFront_interior_apply f K hK N u w _ _ H,lineInFiniteFront_apply]
  have hx0 : q*(f (refresh (w+1,true) eta)-f eta)=g (w+1) := by
    unfold g eta
    rw [absoluteLayout_push_false_idle]; ring
  have hx1 : (1-q)*(f (refresh (w,false) eta)-f eta)=g w := by
    unfold g eta
    rw [absoluteLayout_front_true_idle]; ring
  change q*(f (refresh (w+1,true) eta)-f eta)+(1-q)*(f (refresh (w,false) eta)-f eta)+
    (∑ i : Fin N, g (E i))=∑ i∈K,g i
  rw [hx0,hx1,←Finset.sum_map,Hspan]
  let S := Finset.Ico (w-(N:ℤ)) w
  let T := insert (w+1) (insert w S)
  have hw : w∉S := by simp [S]
  have hw1 : w+1∉insert w S := by simp [S,show w+1≠w by omega, show ¬w+1 < w by omega]
  rw [add_assoc,←Finset.sum_insert hw,←Finset.sum_insert hw1]
  change (∑ i∈T,g i)=∑ i∈K,g i
  have hDiff (i : ℤ) (hi : i∈K) (hiT : i∉T) : g i=0 := by
    have h0 : w-(N:ℤ) ≤ i := by have := H i hi; omega
    have h1 : w+1 < i := by
      change i∉insert (w+1) (insert w S) at hiT
      simp only [Finset.mem_insert,not_or,S,Finset.mem_Ico] at hiT
      omega
    exact hFar i h1
  calc
    _ = ∑ i ∈ T∩K,g i := (Finset.sum_subset Finset.inter_subset_left
      (fun i hi hI=>hg i (fun hiK=>hI (Finset.mem_inter.mpr ⟨hi,hiK⟩)))).symm
    _ = _ := Finset.sum_subset Finset.inter_subset_right
      (fun i hi hI=>hDiff i hi (fun hiT=>hI (Finset.mem_inter.mpr ⟨hiT,hi⟩)))

#print axioms fullMarkedGen_lineInFiniteFront
end FA1FLine
