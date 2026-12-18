import FA1FRingMixingAnalytic
open scoped BigOperators
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

private lemma coordinateSwap_inv (k : ℕ) (X : Type) (b : Fin k) :
    Function.Involutive (fun (a : (Fin k→X) × X)=> (Function.update a.1 b a.2,a.1 b)) := by
  rintro ⟨z,w⟩
  apply Prod.ext
  · funext i
    by_cases hi : i=b
    · subst i; simp
    · simp [Function.update_of_ne hi]
  · simp

def coordinateSwap (k : ℕ) (X : Type) (b : Fin k) :
    (Fin k→X) × X ≃ (Fin k→X) × X where
  toFun a := (Function.update a.1 b a.2,a.1 b)
  invFun a := (Function.update a.1 b a.2,a.1 b)
  left_inv := coordinateSwap_inv k X b
  right_inv := coordinateSwap_inv k X b

lemma coordinateSwap_weight {X : Type} (π : X→ℝ) (k : ℕ) (b : Fin k) (z : Fin k→X) (w : X) :
    (∏ i,π ((Function.update z b w) i))*π (z b)=(∏ i,π (z i))*π w := by
  rw [←Finset.mul_prod_erase Finset.univ (fun i=>π ((Function.update z b w) i)) (Finset.mem_univ b),
      ←Finset.mul_prod_erase Finset.univ (fun i=>π (z i)) (Finset.mem_univ b)]
  have E : ∏ i∈Finset.univ.erase b,π ((Function.update z b w) i) =
      ∏ i∈Finset.univ.erase b,π (z i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [E,Function.update_self]
  ring

lemma actual_block_conditional_redraw {X : Type} [Fintype X] (π : X→ℝ) (hπ : ∑ z,π z=1)
    (k : ℕ) (b : Fin k) (H : (Fin k→X)→ℝ) :
    (∑ z, (∏ i,π (z i))*∑ w,π w*H (Function.update z b w)) =
      ∑ z, (∏ i,π (z i))*H z := by
  let F (zw : (Fin k→X)×X) := (∏ i,π (zw.1 i))*π zw.2*H zw.1
  have Q : (∑ z : Fin k→X, (∏ i,π (z i))*∑ w,π w*H (Function.update z b w)) =
      ∑ zw, F (coordinateSwap k X b zw) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change (∏ i,π (z i))*(π w*H (Function.update z b w)) =
      (∏ i,π ((Function.update z b w) i))*π (z b)*H (Function.update z b w)
    rw [coordinateSwap_weight]
    ring
  rw [Q,(coordinateSwap k X b).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  change (∑ w, (∏ i,π (z i))*π w*H z)=(∏ i,π (z i))*H z
  calc
    _ = ∑ w,(∏ i,π (z i))*H z*π w := by apply Finset.sum_congr rfl; intro w _; ring
    _ = _ := by rw [←Finset.mul_sum,hπ,mul_one]

private lemma section_plainForm_update (q : ℝ) (r k : ℕ) (b : Fin k)
    (F : (Fin k→Fin (blockWidth r)→Bool)→ℝ) (z : Fin k→Fin (blockWidth r)→Bool)
    :
    gatedDirichlet q flatNonempty flatEnabled (fun z' => F (Function.update z b z')) =
      (1/2)* ∑ u, flatWeight q (blockWidth r) u *
        ∑ p, allowedFlipRate q flatNonempty flatEnabled p u *
          (F (Function.update (Function.update z b u) b (toggle p u))-F (Function.update z b u))^2 := by
  unfold gatedDirichlet flatWeight
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Function.update_idem]
  ring

theorem actual_flat_product_is_section_energy (q : ℝ) (r k : ℕ) (hq : 0<q) (hQ : q<1)
    (F : (Fin k→Fin (blockWidth r)→Bool)→ℝ) :
    (∑ z,flatProductWeight q z*∑ b,gatedDirichlet q flatNonempty flatEnabled
      (fun w=>F (Function.update z b w)))=flatProductDirichlet q F := by
  let π := flatWeight q (blockWidth r)
  have H : ∃ x : Fin (blockWidth r)→Bool,flatNonempty x :=
    ⟨fun _=>true,⟨⟨0,by unfold blockWidth; positivity⟩,rfl⟩⟩
  have hπ : ∑ z,π z=1 := conditionedBernWeight_normalized hq hQ flatNonempty H
  let energy (b : Fin k) (z : Fin k→Fin (blockWidth r)→Bool) : ℝ :=
    ∑ p, allowedFlipRate q flatNonempty flatEnabled p (z b) *
      (F (Function.update z b (toggle p (z b)))-F z)^2
  have L (z : Fin k→Fin (blockWidth r)→Bool) (b : Fin k) :
      gatedDirichlet q flatNonempty flatEnabled (fun w=>F (Function.update z b w)) =
        (1/2)*∑ w,π w*energy b (Function.update z b w) := by
    simp [section_plainForm_update q r k b F z,π,energy]
  simp only [L]
  have E : (∑ z,flatProductWeight q z*(∑ b, (1/2)*(∑ w,π w*energy b (Function.update z b w)))) =
      (1/2)*∑ b,∑ z,flatProductWeight q z*(∑ w,π w*energy b (Function.update z b w)) := by
    calc
      _ = ∑ z,∑ b,(1/2)*(flatProductWeight q z*(∑ w,π w*energy b (Function.update z b w))) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
  rw [E]
  simp_rw [show ∀ z : Fin k→Fin (blockWidth r)→Bool,
    flatProductWeight q z=∏ i,π (z i) from fun _=>rfl,
    actual_block_conditional_redraw π hπ k]
  unfold flatProductDirichlet
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [energy,Finset.mul_sum,mul_assoc,flatProductWeight]
  rfl

#print axioms actual_flat_product_is_section_energy
end FA1FLine
