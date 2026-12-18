import FA1FRingTensorEnergy
import Mathlib.Logic.Equiv.Set
open scoped BigOperators
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq K] [DecidableEq V]

/-- Exact finite Bernoulli marginal, for an arbitrary injective copy of the
coordinates on which an observable depends. -/
theorem bernoulli_marginal_injective (q : ℝ) (e : K↪V) (F : (K→Bool)→ℝ) :
    (∑ x : V→Bool,bernWeight q x*F (x ∘ e)) = ∑ y : K→Bool,bernWeight q y*F y := by
  let R := Set.range e
  let e₁ : K ≃ R := Equiv.ofInjective e e.injective
  let partition : K ⊕ ↥(Rᶜ : Set V) ≃ V := (Equiv.sumCongr e₁ (Equiv.refl _)).trans (Equiv.Set.sumCompl R)
  have P (a : K) : partition (Sum.inl a)=e a := rfl
  have T (a : ↥(Rᶜ : Set V)) : partition (Sum.inr a)=a.val := rfl
  let law : (V→Bool) ≃ ((K→Bool)×(↥(Rᶜ : Set V)→Bool)) :=
    (Equiv.arrowCongr partition.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have Fst (x : V→Bool) : (law x).1 = x ∘ e := rfl
  have Snd (x : V→Bool) : (law x).2 = fun a=> x a.val := rfl
  have W (x : V→Bool) : bernWeight q x=bernWeight q (law x).1*bernWeight q (law x).2 := by
    unfold bernWeight
    rw [←partition.prod_comp (fun i=>spinWeight q (x i)),Fintype.prod_sum_type]
    rfl
  rw [←law.symm.sum_comp]
  simp_rw [←Fst,W,Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  change (∑ z,bernWeight q y*bernWeight q z*F y)=_
  simp_rw [mul_right_comm (bernWeight q y)]
  rw [←Finset.mul_sum,bernWeight_normalized,mul_one]

def restrictChart {m l : ℤ} (K : Finset ℤ) (H : K⊆cyclicSites m l) :
    (K : Type) ↪ (cyclicSites m l : Type) :=
  ⟨fun i=>⟨i.val,H i.property⟩,fun i j h=>Subtype.ext (congrArg (fun a : (cyclicSites m l : Type)=>a.val) h)⟩

def extendFiniteSupport (K : Finset ℤ) (x : ↥K → Bool) : Layout :=
  fun i=>if hi : i∈K then x ⟨i,hi⟩ else false

def finiteBernCylinderMean (q : ℝ) (K : Finset ℤ) (f : LayoutObs) : ℝ :=
  ∑ x : ↥K → Bool,bernWeight q x*f (extendFiniteSupport K x)

theorem actual_product_ring_cylinder_mean {m l : ℤ} (hm : 0<m) (q : ℝ)
    (K : Finset ℤ) (H : K⊆cyclicSites m l) (f : LayoutObs) (hF : DependsOn f K) :
    finMean (bernWeight q) (fun x : CyclicLayout m l=>f (cyclicLift m l hm x)) =
      finiteBernCylinderMean q K f := by
  unfold finMean finiteBernCylinderMean
  let e := restrictChart K H
  have F (x : CyclicLayout m l) : f (cyclicLift m l hm x) =
      f (extendFiniteSupport K (x ∘ e)) := by
    apply hF
    intro i hi
    simp only [cyclicLift,extendFiniteSupport,Function.comp_apply,dif_pos hi]
    have Q := cyclicRep_of_mem hm (⟨i,H hi⟩ : (cyclicSites m l : Type))
    exact congrArg x Q
  simp_rw [F]
  exact bernoulli_marginal_injective q e (fun x=>f (extendFiniteSupport K x))

#print axioms actual_product_ring_cylinder_mean
end FA1FLine
