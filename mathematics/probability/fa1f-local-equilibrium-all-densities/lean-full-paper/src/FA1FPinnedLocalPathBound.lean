import FA1FPinnedPathsGeometry
noncomputable section
open scoped BigOperators
namespace FA1FLine

def pinMinWeight (q : ℝ) : ℝ := min q (1-q)

theorem pinMinWeight_pos {q : ℝ} (hq : 0<q) (hQ : q<1) : 0<pinMinWeight q :=
  lt_min hq (by linarith)

theorem pinMinWeight_le_one {q : ℝ} (hQ : q≤1) : pinMinWeight q≤1 :=
  (min_le_left _ _).trans hQ

theorem pinMinWeight_le_spinWeight (q : ℝ) (x : Bool) : pinMinWeight q≤spinWeight q x := by
  cases x <;> simp [pinMinWeight,spinWeight]

def localPinnedEnergy {k : ℕ} (q : ℝ) (j ℓ : ℕ) (f : (Fin k→Bool)→ℝ) (x : Fin k→Bool) : ℝ :=
  (pinMinWeight q^ℓ)⁻¹ * ∑ i∈localSites k j ℓ,avgOn (spinWeight q) (localSites k j ℓ) (pinnedRightEdge f i) x

theorem localPinnedEnergy_nonneg {k : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (j ℓ : ℕ) (f : (Fin k→Bool)→ℝ) (x : Fin k→Bool) : 0≤localPinnedEnergy q j ℓ f x := by
  unfold localPinnedEnergy
  apply mul_nonneg (inv_nonneg.mpr (pow_nonneg (pinMinWeight_pos hq hQ).le _))
  exact Finset.sum_nonneg fun i _=>avgOn_nonneg _ (spinWeight_nonneg hq.le hQ.le)
    (spinWeight_normalized q) _ _ (pinnedRightEdge_nonneg f i) x

theorem localPinnedEnergy_edge_bound {k : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (j ℓ : ℕ) (f : (Fin k→Bool)→ℝ) (x y : Fin k→Bool) (i : Fin k)
    (hi : i∈localSites k j ℓ) (hxy : ∀ a∉localSites k j ℓ,x a=y a) :
    pinnedRightEdge f i y≤localPinnedEnergy q j ℓ f x := by
  have K := avgOn_local_upper (spinWeight q) (pinMinWeight_pos hq hQ) (pinMinWeight_le_one hQ.le)
    (pinMinWeight_le_spinWeight q) ℓ (localSites k j ℓ) (localSites_card_le k j ℓ) (pinnedRightEdge f i)
    (pinnedRightEdge_nonneg f i) x y hxy
  refine K.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg (pinMinWeight_pos hq hQ).le _)))
  exact Finset.single_le_sum (f:=fun a=>avgOn (spinWeight q) (localSites k j ℓ) (pinnedRightEdge f a) x)
    (fun a _=>avgOn_nonneg _ (spinWeight_nonneg hq.le hQ.le) (spinWeight_normalized q)
      _ _ (pinnedRightEdge_nonneg f a) x) hi

theorem pinned_toggle_abs_bound {k : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (j ℓ : ℕ) (f : (Fin k→Bool)→ℝ) (x y : Fin k→Bool) (i : Fin k)
    (hi : i∈localSites k j ℓ) (hxy : ∀ a∉localSites k j ℓ,x a=y a)
    (H : pinnedRightEnabled i y) :
    |f (toggle i y)-f y|≤Real.sqrt (localPinnedEnergy q j ℓ f x) := by
  have K := localPinnedEnergy_edge_bound hq hQ j ℓ f x y i hi hxy
  rw [pinnedRightEdge,if_pos H] at K
  have H0 := localPinnedEnergy_nonneg hq hQ j ℓ f x
  rw [←Real.sq_sqrt H0,←sq_abs] at K
  nlinarith [abs_nonneg (f (toggle i y)-f y),Real.sqrt_nonneg (localPinnedEnergy q j ℓ f x)]

theorem fillSuffix_step_abs_bound {k j ℓ a t : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (f : (Fin k→Bool)→ℝ) (x x0 : Fin k→Bool)
    (ha : j≤a) (hat : a<t) (ht : t≤k) (hℓ : t≤j+ℓ) (hs : seedAt x0 t)
    (hxy : ∀ i∉localSites k j ℓ,x i=x0 i) :
    |f (fillSuffix x0 a t)-f (fillSuffix x0 (a+1) t)|≤
      Real.sqrt (localPinnedEnergy q j ℓ f x) := by
  let i : Fin k := ⟨a,by omega⟩
  let y := fillSuffix x0 (a+1) t
  have hi : i∈localSites k j ℓ := (mem_localSites i).mpr ⟨ha,by change a<j+ℓ;omega⟩
  have hxy' (u : Fin k) (hu : u∉localSites k j ℓ) : x u=y u := by
    change x u=fillSuffix x0 (a+1) t u
    rw [fillSuffix_fixed_outside x0 (show j≤a+1 by omega) hℓ u hu]
    exact hxy u hu
  have H : pinnedRightEnabled i y := fillSuffix_pinned_step x0 hat ht hs
  rw [fillSuffix_step x0 hat ht]
  change |f (Function.update y i true)-f y|≤_
  cases hy:y i
  · have E : Function.update y i true=toggle i y := by simp [toggle,hy]
    rw [E]
    exact pinned_toggle_abs_bound hq hQ j ℓ f x y i hi hxy' H
  · have E : Function.update y i true=y := by rw [←hy,Function.update_eq_self]
    rw [E,sub_self,abs_zero]
    exact Real.sqrt_nonneg _

theorem fillSuffix_path_abs_bound {k j ℓ a t : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (f : (Fin k→Bool)→ℝ) (x x0 : Fin k→Bool)
    (ha : j≤a) (hat : a≤t) (ht : t≤k) (hℓ : t≤j+ℓ) (hs : seedAt x0 t)
    (hxy : ∀ i∉localSites k j ℓ,x i=x0 i) :
    |f (fillSuffix x0 a t)-f x0|≤(↑(t-a):ℝ)*Real.sqrt (localPinnedEnergy q j ℓ f x) := by
  by_cases E : a=t
  · subst a;simp [fillSuffix_end]
  have hlt : a<t := lt_of_le_of_ne hat E
  have K := fillSuffix_path_abs_bound (a:=a+1) hq hQ f x x0 (by omega) (by omega) ht hℓ hs hxy
  have H := fillSuffix_step_abs_bound hq hQ f x x0 ha hlt ht hℓ hs hxy
  have T := abs_sub_le (f (fillSuffix x0 a t)) (f (fillSuffix x0 (a+1) t)) (f x0)
  have E' : (↑(t-(a+1)):ℝ)+1=(↑(t-a):ℝ) := by exact_mod_cast (show t-(a+1)+1=t-a by omega)
  calc
    _ ≤ _+_ := T
    _ ≤ Real.sqrt (localPinnedEnergy q j ℓ f x)+(↑(t-(a+1)):ℝ)*Real.sqrt (localPinnedEnergy q j ℓ f x) :=
      add_le_add H K
    _ = _ := by rw [←E'];ring
termination_by t-a
decreasing_by omega

theorem goodWindow_flip_abs_bound {k j ℓ : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (hj : j<k) (hℓ : 0<ℓ) (f : (Fin k→Bool)→ℝ) (x : Fin k→Bool)
    (hgood : windowBad k j ℓ x=0) :
    |f (toggle ⟨j,hj⟩ x)-f x|≤(2*(ℓ:ℝ)+1)*Real.sqrt (localPinnedEnergy q j ℓ f x) := by
  obtain ⟨t,hjt,ht,htℓ,hs⟩ := window_good_seed hj x hgood
  let i : Fin k := ⟨j,hj⟩
  let y := fillSuffix x (j+1) t
  let z := toggle i x
  have hy : pinnedRightEnabled i y := fillSuffix_pinned_step x hjt ht hs
  have hi : i∈localSites k j ℓ := (mem_localSites i).mpr ⟨le_rfl,by change j<j+ℓ;omega⟩
  have hyx : ∀ u∉localSites k j ℓ,x u=y u := fun u hu=>(fillSuffix_fixed_outside x (show j≤j+1 by omega) htℓ u hu).symm
  have hzx : ∀ u∉localSites k j ℓ,x u=z u := fun u hu=>(toggle_fixed_outside x hj hℓ u hu).symm
  have P := fillSuffix_path_abs_bound (j:=j) (ℓ:=ℓ) (a:=j+1) (t:=t) hq hQ f x x (by omega) (by omega) ht htℓ hs (fun _ _=>rfl)
  have Q := fillSuffix_path_abs_bound (j:=j) (ℓ:=ℓ) (a:=j+1) (t:=t) hq hQ f x z (by omega) (by omega) ht htℓ
    (seedAt_toggle_below x hj hjt hs) hzx
  rw [show fillSuffix z (j+1) t=toggle i y from fillSuffix_toggle_comm x hj (by omega)] at Q
  have R := pinned_toggle_abs_bound hq hQ j ℓ f x y i hi hyx hy
  have T1 := abs_sub_le (f z) (f (toggle i y)) (f x)
  have T2 := abs_sub_le (f (toggle i y)) (f y) (f x)
  rw [abs_sub_comm (f z) (f (toggle i y))] at T1
  have J : (↑(t-(j+1)):ℝ)≤(ℓ:ℝ) := by exact_mod_cast (show t-(j+1)≤ℓ by omega)
  have J' := mul_le_mul_of_nonneg_right J (Real.sqrt_nonneg (localPinnedEnergy q j ℓ f x))
  change |f z-f x|≤_
  change |f y-f x|≤_ at P
  linarith only [T1,T2,P,Q,R,J']

#print axioms fillSuffix_path_abs_bound
#print axioms goodWindow_flip_abs_bound
end FA1FLine
