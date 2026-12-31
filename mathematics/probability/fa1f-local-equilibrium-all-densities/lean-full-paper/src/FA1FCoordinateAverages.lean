import FA1FFinitePiTensor

noncomputable section
open scoped BigOperators
namespace FA1FLine

def coordAvg {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (i : Fin k)
    (f : (Fin k→X)→ℝ) (x : Fin k→X) : ℝ := ∑ y,π y*f (Function.update x i y)

def prodInner {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (f g : (Fin k→X)→ℝ) : ℝ := weightedMean (productWeight π k) (fun x=>f x*g x)

theorem coordAvg_update {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (i : Fin k)
    (f : (Fin k→X)→ℝ) (x : Fin k→X) (z : X) :
    coordAvg π i f (Function.update x i z)=coordAvg π i f x := by
  simp [coordAvg,Function.update_idem]

theorem coordAvg_idem {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (Hπ : ∑ x,π x=1)
    (i : Fin k) (f : (Fin k→X)→ℝ) : coordAvg π i (coordAvg π i f)=coordAvg π i f := by
  funext x
  change (∑ y,π y*coordAvg π i f (Function.update x i y))=coordAvg π i f x
  simp_rw [coordAvg_update]
  rw [←Finset.sum_mul,Hπ,one_mul]

theorem coordAvg_add {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (i : Fin k)
    (f g : (Fin k→X)→ℝ) :
    coordAvg π i (f+g)=coordAvg π i f+coordAvg π i g := by
  funext x
  simp [coordAvg,mul_add,Finset.sum_add_distrib]

theorem coordAvg_sub {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (i : Fin k)
    (f g : (Fin k→X)→ℝ) :
    coordAvg π i (f-g)=coordAvg π i f-coordAvg π i g := by
  funext x
  simp [coordAvg,mul_sub,Finset.sum_sub_distrib]

theorem coordAvg_smul {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (i : Fin k)
    (r : ℝ) (f : (Fin k→X)→ℝ) :
    coordAvg π i (r•f)=r•coordAvg π i f := by
  funext x
  simp only [coordAvg,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro y _;ring

theorem coordAvg_comm {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (i j : Fin k)
    (f : (Fin k→X)→ℝ) : coordAvg π i (coordAvg π j f)=coordAvg π j (coordAvg π i f) := by
  by_cases h : i=j
  · subst j;rfl
  funext x
  unfold coordAvg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro y _
  apply Finset.sum_congr rfl;intro z _
  rw [Function.update_comm h]
  ring

theorem productWeight_update_balance {X : Type*} {k : ℕ} (π : X→ℝ) (i : Fin k)
    (x : Fin k→X) (y : X) :
    productWeight π k x*π y=productWeight π k (Function.update x i y)*π (x i) := by
  unfold productWeight
  rw [←Finset.mul_prod_erase Finset.univ (fun j=>π (x j)) (Finset.mem_univ i),
    ←Finset.mul_prod_erase Finset.univ (fun j=>π (Function.update x i y j)) (Finset.mem_univ i)]
  have E : ∏ j∈Finset.univ.erase i,π (Function.update x i y j)=∏ j∈Finset.univ.erase i,π (x j) := by
    apply Finset.prod_congr rfl;intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [E,Function.update_self]
  ring

private def coordSwap {X : Type*} {k : ℕ} (i : Fin k) (p : (Fin k→X)×X) :
    (Fin k→X)×X := (Function.update p.1 i p.2,p.1 i)

private theorem coordSwap_involutive {X : Type*} {k : ℕ} (i : Fin k) :
    Function.Involutive (coordSwap (X:=X) i) := by
  intro p;rcases p with ⟨x,y⟩
  simp [coordSwap,Function.update_idem]

theorem coordAvg_selfAdjoint {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (i : Fin k)
    (f g : (Fin k→X)→ℝ) : prodInner π f (coordAvg π i g)=prodInner π (coordAvg π i f) g := by
  unfold prodInner weightedMean coordAvg
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [←Fintype.sum_prod_type',←Fintype.sum_prod_type']
  let e := (coordSwap_involutive (X:=X) i).toPerm (coordSwap i)
  apply Fintype.sum_equiv e
  intro p
  rcases p with ⟨x,y⟩
  change productWeight π k x*(f x*(π y*g (Function.update x i y))) =
    productWeight π k (Function.update x i y)*((π (x i)*f (Function.update (Function.update x i y) i (x i)))*g (Function.update x i y))
  rw [Function.update_idem,Function.update_eq_self]
  calc
    _ = (productWeight π k x*π y)*(f x*g (Function.update x i y)) := by ring
    _ = _ := by rw [productWeight_update_balance];ring

theorem prodInner_swap {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (f g : (Fin k→X)→ℝ) : prodInner π f g=prodInner π g f := by
  unfold prodInner weightedMean
  apply Finset.sum_congr rfl;intro x _;ring

theorem prodInner_sub_right {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (f g h : (Fin k→X)→ℝ) : prodInner π f (g-h)=prodInner π f g-prodInner π f h := by
  simp [prodInner,weightedMean,mul_sub,Finset.sum_sub_distrib]

theorem prodInner_nonneg_self {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (hπ : ∀ x,0≤π x) (f : (Fin k→X)→ℝ) : 0≤prodInner π f f :=
  Finset.sum_nonneg fun x _=>mul_nonneg (productWeight_nonneg π hπ k x) (mul_self_nonneg _)

theorem coordAvg_orthogonal {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (Hπ : ∑ x,π x=1)
    (i : Fin k) (f g : (Fin k→X)→ℝ) : prodInner π (f-coordAvg π i f) (coordAvg π i g)=0 := by
  rw [prodInner_swap,prodInner_sub_right,coordAvg_selfAdjoint]
  rw [coordAvg_idem π Hπ]
  ring

#print axioms coordAvg_selfAdjoint
#print axioms coordAvg_comm
#print axioms coordAvg_orthogonal
end FA1FLine
