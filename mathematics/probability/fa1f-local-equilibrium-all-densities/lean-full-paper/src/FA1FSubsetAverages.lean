import FA1FCoordinateAverages

noncomputable section
open scoped BigOperators
namespace FA1FLine

def coordAvgLin {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (i : Fin k) :
    Module.End ℝ ((Fin k→X)→ℝ) where
  toFun := coordAvg π i
  map_add' := coordAvg_add π i
  map_smul' := coordAvg_smul π i

theorem coordAvgLin_comm {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (i j : Fin k) :
    Commute (coordAvgLin π i) (coordAvgLin π j) := by
  ext f x
  exact congrFun (coordAvg_comm π i j f) x

def avgOnLin {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (s : Finset (Fin k)) :
    Module.End ℝ ((Fin k→X)→ℝ) :=
  s.noncommProd (coordAvgLin π) (fun i _ j _ _=>coordAvgLin_comm π i j)

def avgOn {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (s : Finset (Fin k))
    (f : (Fin k→X)→ℝ) : (Fin k→X)→ℝ := avgOnLin π s f

@[simp] theorem avgOn_empty {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (f : (Fin k→X)→ℝ) :
    avgOn π ∅ f=f := by simp [avgOn,avgOnLin,Finset.noncommProd_empty]

theorem avgOn_insert {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (s : Finset (Fin k)) (i : Fin k) (hi : i∉s) (f : (Fin k→X)→ℝ) :
    avgOn π (insert i s) f=coordAvg π i (avgOn π s f) := by
  unfold avgOn avgOnLin
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,Module.End.mul_apply]
  rfl

theorem avgOn_coordAvg_comm {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (s : Finset (Fin k)) (i : Fin k) (f : (Fin k→X)→ℝ) :
    avgOn π s (coordAvg π i f)=coordAvg π i (avgOn π s f) := by
  have C := Finset.noncommProd_commute s (coordAvgLin π) (fun i _ j _ _=>coordAvgLin_comm π i j)
    (coordAvgLin π i) (fun j _=>coordAvgLin_comm π i j)
  exact congrArg (fun L : Module.End ℝ ((Fin k→X)→ℝ)=>L f) C.eq.symm

theorem avgOn_union {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (s t : Finset (Fin k)) (hst : Disjoint s t) (f : (Fin k→X)→ℝ) :
    avgOn π (s∪t) f=avgOn π s (avgOn π t f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hit : i∉t := fun H=>Finset.disjoint_left.mp hst (Finset.mem_insert_self _ _) H
    have hs : Disjoint s t := hst.mono_left (Finset.subset_insert ..)
    have H : i∉s∪t := by simp [hi,hit]
    rw [Finset.insert_union,avgOn_insert π _ _ H,avgOn_insert π _ _ hi,ih hs]

theorem avgOn_add {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (s : Finset (Fin k)) (f g : (Fin k→X)→ℝ) :
    avgOn π s (f+g)=avgOn π s f+avgOn π s g := (avgOnLin π s).map_add f g

theorem avgOn_sub {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (s : Finset (Fin k)) (f g : (Fin k→X)→ℝ) :
    avgOn π s (f-g)=avgOn π s f-avgOn π s g := (avgOnLin π s).map_sub f g

theorem avgOn_smul {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (s : Finset (Fin k)) (r : ℝ) (f : (Fin k→X)→ℝ) :
    avgOn π s (r•f)=r•avgOn π s f := (avgOnLin π s).map_smul r f

theorem avgOn_fixed_coord {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (Hπ : ∑ x,π x=1) (s : Finset (Fin k)) (i : Fin k) (hi : i∈s) (f : (Fin k→X)→ℝ) :
    coordAvg π i (avgOn π s f)=avgOn π s f := by
  have E : s=insert i (s.erase i) := (Finset.insert_erase hi).symm
  conv_lhs=>rw [E,avgOn_insert π _ _ (Finset.notMem_erase _ _)]
  rw [coordAvg_idem π Hπ,←avgOn_insert π _ _ (Finset.notMem_erase _ _),←E]

theorem avgOn_monotone {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (hπ : ∀ x,0≤π x)
    (s : Finset (Fin k)) (f g : (Fin k→X)→ℝ) (h : ∀ x,f x≤g x) (x : Fin k→X) :
    avgOn π s f x≤avgOn π s g x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using h x
  | insert i s hi ih =>
    rw [avgOn_insert π _ _ hi,avgOn_insert π _ _ hi]
    exact Finset.sum_le_sum fun y _=>mul_le_mul_of_nonneg_left (ih (Function.update x i y)) (hπ y)

theorem avgOn_const {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (Hπ : ∑ x,π x=1)
    (s : Finset (Fin k)) (c : ℝ) : avgOn π s (fun _=>c)=fun _=>c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [avgOn_insert π _ _ hi,ih]
    funext x
    simp [coordAvg,←Finset.sum_mul,Hπ]

theorem avgOn_selfAdjoint {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (s : Finset (Fin k)) (f g : (Fin k→X)→ℝ) :
    prodInner π f (avgOn π s g)=prodInner π (avgOn π s f) g := by
  induction s using Finset.induction_on generalizing f g with
  | empty => simp
  | insert i s hi ih =>
    rw [avgOn_insert π _ _ hi,coordAvg_selfAdjoint,ih,avgOn_coordAvg_comm,←avgOn_insert π _ _ hi]

theorem avgOn_mean_invariant {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (Hπ : ∑ x,π x=1)
    (s : Finset (Fin k)) (f : (Fin k→X)→ℝ) :
    weightedMean (productWeight π k) (avgOn π s f)=weightedMean (productWeight π k) f := by
  have H := avgOn_selfAdjoint π s (fun _=>1) f
  rw [avgOn_const π Hπ,prodInner,prodInner] at H
  simpa only [one_mul] using H

theorem avgOn_update_of_mem {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (Hπ : ∑ x,π x=1)
    (s : Finset (Fin k)) (i : Fin k) (hi : i∈s) (f : (Fin k→X)→ℝ) (x : Fin k→X) (y : X) :
    avgOn π s f (Function.update x i y)=avgOn π s f x := by
  have E := avgOn_fixed_coord π Hπ s i hi f
  conv_lhs=>rw [←E,coordAvg_update]
  rw [E]

theorem avgOn_univ_constant {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (Hπ : ∑ x,π x=1)
    (f : (Fin k→X)→ℝ) (x y : Fin k→X) :
    avgOn π Finset.univ f x=avgOn π Finset.univ f y := by
  let z (s : Finset (Fin k)) (i : Fin k) := if i∈s then y i else x i
  have P (s : Finset (Fin k)) : avgOn π Finset.univ f (z s)=avgOn π Finset.univ f x := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | insert i s hi ih =>
      have E : z (insert i s)=Function.update (z s) i (y i) := by
        funext j;by_cases h : j=i
        · subst j;simp [z]
        · simp [z,h]
      rw [E,avgOn_update_of_mem π Hπ _ _ (Finset.mem_univ i),ih]
  have H := P Finset.univ
  simpa [z] using H.symm

theorem avgOn_univ_mean {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (Hπ : ∑ x,π x=1)
    (f : (Fin k→X)→ℝ) (x : Fin k→X) :
    avgOn π Finset.univ f x=weightedMean (productWeight π k) f := by
  rw [←avgOn_mean_invariant π Hπ Finset.univ f]
  unfold weightedMean
  simp_rw [←avgOn_univ_constant π Hπ f x]
  rw [←Finset.sum_mul,productWeight_normalized π Hπ k,one_mul]

#print axioms avgOn_union
#print axioms avgOn_selfAdjoint
#print axioms avgOn_univ_mean
end FA1FLine
