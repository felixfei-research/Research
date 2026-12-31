import FA1FPinnedWindowMask
noncomputable section
open scoped BigOperators
namespace FA1FLine

theorem avgOn_eq_of_fixed {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (s : Finset (Fin k)) (f : (Fin k→X)→ℝ) (h : ∀ i∈s,coordAvg π i f=f) :
    avgOn π s f=f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [avgOn_insert π s i hi,ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)),h i (Finset.mem_insert_self _ _)]

theorem avgOn_fixed_from_subset {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (Hπ : ∑ x,π x=1)
    (s t : Finset (Fin k)) (hst : s⊆t) (f : (Fin k→X)→ℝ) :
    avgOn π s (avgOn π t f)=avgOn π t f :=
  avgOn_eq_of_fixed π s _ (fun i hi=>avgOn_fixed_coord π Hπ t i (hst hi) f)

theorem prefixDiff_fixed_tail {X : Type*} [Fintype X] {k j : ℕ} (π : X→ℝ)
    (Hπ : ∑ x,π x=1) (f : (Fin k→X)→ℝ) (i : Fin k) (hi : i∈tailSites k (j+1))
    (x : Fin k→X) (y : X) :
    prefixDiff π f j (Function.update x i y)=prefixDiff π f j x := by
  have hi' : i∈tailSites k j := by
    simp only [tailSites,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢;omega
  unfold prefixDiff prefixAvg
  simp only [Pi.sub_apply,avgOn_update_of_mem π Hπ _ _ hi,avgOn_update_of_mem π Hπ _ _ hi']

theorem window_martingale_identity {q : ℝ} {k j ℓ : ℕ} (hj : j<k) (f : (Fin k→Bool)→ℝ) :
    (1-windowBadRate q k j ℓ)•prefixDiff (spinWeight q) f j =
      avgOn (spinWeight q) (tailSites k (j+1))
        ((fun x=>1-windowBad k j ℓ x)*(f-coordAvg (spinWeight q) ⟨j,hj⟩ f)) +
      avgOn (spinWeight q) (tailSites k (j+1))
        (windowBad k j ℓ*((prefixAvg (spinWeight q) f (windowEnd k j ℓ)-prefixAvg (spinWeight q) f (j+1))-
          coordAvg (spinWeight q) ⟨j,hj⟩ (prefixAvg (spinWeight q) f (windowEnd k j ℓ)-prefixAvg (spinWeight q) f (j+1)))) := by
  let π := spinWeight q
  let s := tailSites k (j+1)
  let w := windowSites k j ℓ
  let m := windowEnd k j ℓ
  let v := tailSites k m
  let i : Fin k := ⟨j,hj⟩
  let b := windowBad k j ℓ
  let r := windowBadRate q k j ℓ
  let g (n : ℕ) := prefixAvg π f n
  let d := prefixDiff π f j
  let u := f-coordAvg π i f
  let U := g m-coordAvg π i (g m)
  let Z := (g m-g (j+1))-coordAvg π i (g m-g (j+1))
  have Hπ : ∑ x,π x=1 := spinWeight_normalized q
  have Hsplit : s=w∪v := windowSites_split hj
  have Hdisj : Disjoint w v := windowSites_disjoint k j ℓ
  have Hfixed : ∀ l∈v,∀ x y,b (Function.update x l y)=b x := by
    intro l hl;apply windowBad_update_far
    simpa [v,tailSites,m] using hl
  have H0 : avgOn π s u=d := (prefixDiff_as_tail_projection π f hj).symm
  have H1 : avgOn π v u=U := by
    unfold u U g prefixAvg
    rw [avgOn_sub,avgOn_coordAvg_comm]
  have H2 : avgOn π v U=U := by
    unfold U g prefixAvg
    rw [avgOn_sub,avgOn_coordAvg_comm,
      avgOn_fixed_from_subset π Hπ _ _ (Finset.Subset.rfl)]
  have H3 : avgOn π s (b*u)=avgOn π s (b*U) := by
    rw [Hsplit,avgOn_union π w v Hdisj,avgOn_mul_of_fixed π v u b Hfixed,H1,
      avgOn_union π w v Hdisj,avgOn_mul_of_fixed π v U b Hfixed,H2]
  have H4 : d=g (j+1)-coordAvg π i (g (j+1)) := by
    change prefixDiff π f j=_
    unfold prefixDiff
    rw [prefixAvg_succ_proj π f hj]
  have H5 : U=d+Z := by
    rw [H4]
    unfold Z U
    rw [coordAvg_sub]
    abel
  have H6 : avgOn π s (b*d)=r•d := by
    have K : ∀ l∈s,∀ x y,d (Function.update x l y)=d x :=
      fun l hl=>prefixDiff_fixed_tail π Hπ f l hl
    rw [mul_comm,avgOn_mul_of_fixed π s b d K]
    have E : avgOn π s b=fun _=>r := windowBad_actual_average k j ℓ hj
    rw [E]
    funext x
    simp [mul_comm]
  have H7 : avgOn π s u=avgOn π s ((fun x=>1-b x)*u)+avgOn π s (b*u) := by
    rw [←avgOn_add]
    congr 1
    funext x;simp only [Pi.add_apply,Pi.mul_apply];ring
  rw [H0,H3,H5,mul_add,avgOn_add,H6] at H7
  change (1-r)•d = avgOn π s ((fun x=>1-b x)*u)+avgOn π s (b*Z)
  funext x
  have H := congrFun H7 x
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply] at H ⊢
  linarith

#print axioms window_martingale_identity
end FA1FLine
