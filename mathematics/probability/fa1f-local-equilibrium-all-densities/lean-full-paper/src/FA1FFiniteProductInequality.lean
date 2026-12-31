import FA1FFiniteEntropyMix
noncomputable section
open scoped BigOperators
namespace FA1FLine

def weightedMean {X : Type*} [Fintype X] (π f : X→ℝ) : ℝ := ∑ x,π x*f x

def weightedVariance {X : Type*} [Fintype X] (π f : X→ℝ) : ℝ :=
  weightedMean π (fun x=>(f x-weightedMean π f)^2)

theorem weightedVariance_expand {X : Type*} [Fintype X] (π f : X→ℝ)
    (Hπ : ∑ x,π x=1) :
    weightedVariance π f = weightedMean π (fun x=>f x^2)-(weightedMean π f)^2 := by
  let m := weightedMean π f
  change (∑ x,π x*(f x-m)^2) = (∑ x,π x*f x^2)-m^2
  calc
    _ = ∑ x,(π x*f x^2-2*m*(π x*f x)+π x*m^2) := by
      apply Finset.sum_congr rfl;intro x _;ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,Hπ]
      dsimp [m,weightedMean]; ring

theorem weightedMean_jensen_square {X : Type*} [Fintype X] (π f : X→ℝ)
    (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1) :
    (weightedMean π f)^2 ≤ weightedMean π (fun x=>f x^2) := by
  have H : 0≤weightedVariance π f := Finset.sum_nonneg fun x _=>mul_nonneg (hπ x) (sq_nonneg _)
  rw [weightedVariance_expand π f Hπ] at H
  linarith

theorem weightedMean_product {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X→ℝ) (ρ : Y→ℝ) (F : X→Y→ℝ) :
    weightedMean (fun z:X×Y=>π z.1*ρ z.2) (fun z=>F z.1 z.2) =
      weightedMean π (fun x=>weightedMean ρ (F x)) := by
  unfold weightedMean
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro x _
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro y _;ring

theorem weightedMean_product_swap {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X→ℝ) (ρ : Y→ℝ) (F : X→Y→ℝ) :
    weightedMean π (fun x=>weightedMean ρ (F x)) =
    weightedMean ρ (fun y=>weightedMean π (fun x=>F x y)) := by
  unfold weightedMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro y _
  apply Finset.sum_congr rfl;intro x _;ring

theorem weightedEntropy_product_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X→ℝ) (ρ : Y→ℝ) (F : X→Y→ℝ)
    (hπ : ∀ x,0≤π x) (hρ : ∀ y,0≤ρ y) (hF : ∀ x y,0≤F x y) :
    weightedEntropy (fun z:X×Y=>π z.1*ρ z.2) (fun z=>F z.1 z.2) ≤
      weightedMean π (fun x=>weightedEntropy ρ (F x)) +
        weightedMean ρ (fun y=>weightedEntropy π (fun x=>F x y)) := by
  have E : weightedEntropy (fun z:X×Y=>π z.1*ρ z.2) (fun z=>F z.1 z.2) =
      weightedMean π (fun x=>weightedEntropy ρ (F x)) +
      weightedEntropy π (fun x=>weightedMean ρ (F x)) := by
    unfold weightedEntropy
    change weightedMean (fun z:X×Y=>π z.1*ρ z.2) (fun z=>F z.1 z.2*Real.log (F z.1 z.2)) -
      weightedMean (fun z:X×Y=>π z.1*ρ z.2) (fun z=>F z.1 z.2) *
        Real.log (weightedMean (fun z:X×Y=>π z.1*ρ z.2) (fun z=>F z.1 z.2)) = _
    rw [weightedMean_product π ρ (fun x y=>F x y*Real.log (F x y)),weightedMean_product π ρ F]
    unfold weightedMean
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [E]
  exact add_le_add_left (weightedEntropy_mix π ρ F hπ hρ hF) _

theorem weightedVariance_mix {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X→ℝ) (ρ : Y→ℝ) (F : X→Y→ℝ)
    (hπ : ∀ x,0≤π x) (hρ : ∀ y,0≤ρ y) (Hρ : ∑ y,ρ y=1) :
    weightedVariance π (fun x=>weightedMean ρ (F x)) ≤
      weightedMean ρ (fun y=>weightedVariance π (fun x=>F x y)) := by
  let C (x : X) (y : Y) := F x y-weightedMean π (fun a=>F a y)
  have E (x : X) : weightedMean ρ (F x)-weightedMean π (fun x=>weightedMean ρ (F x)) =
      weightedMean ρ (C x) := by
    rw [weightedMean_product_swap π ρ F]
    unfold weightedMean C
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    rfl
  unfold weightedVariance
  have P : ∀ x,(weightedMean ρ (F x)-weightedMean π (fun x=>weightedMean ρ (F x)))^2 ≤
         weightedMean ρ (fun y=>(C x y)^2) := by
    intro x;rw [E];exact weightedMean_jensen_square ρ (C x) hρ Hρ
  calc
    _ ≤ weightedMean π (fun x=>weightedMean ρ (fun y=>(C x y)^2)) :=
      Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (P x) (hπ x)
    _ = _ := weightedMean_product_swap π ρ (fun x y=>(C x y)^2)

theorem weightedVariance_product_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X→ℝ) (ρ : Y→ℝ) (F : X→Y→ℝ)
    (hπ : ∀ x,0≤π x) (hρ : ∀ y,0≤ρ y) (Hπ : ∑ x,π x=1) (Hρ : ∑ y,ρ y=1) :
    weightedVariance (fun z:X×Y=>π z.1*ρ z.2) (fun z=>F z.1 z.2) ≤
      weightedMean π (fun x=>weightedVariance ρ (F x)) +
        weightedMean ρ (fun y=>weightedVariance π (fun x=>F x y)) := by
  have H : ∑ z:X×Y,π z.1*ρ z.2=1 := by
    rw [Fintype.sum_prod_type];simp_rw [←Finset.mul_sum,Hρ,mul_one];exact Hπ
  have E : weightedVariance (fun z:X×Y=>π z.1*ρ z.2) (fun z=>F z.1 z.2) =
      weightedMean π (fun x=>weightedVariance ρ (F x)) +
      weightedVariance π (fun x=>weightedMean ρ (F x)) := by
    rw [weightedVariance_expand _ _ H,weightedVariance_expand _ _ Hπ]
    simp_rw [weightedVariance_expand ρ _ Hρ]
    rw [weightedMean_product π ρ (fun x y=>F x y^2),weightedMean_product π ρ F]
    unfold weightedMean
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [E]
  exact add_le_add_left (weightedVariance_mix π ρ F hπ hρ Hρ) _

#print axioms weightedVariance_expand
#print axioms weightedEntropy_product_bound
#print axioms weightedVariance_product_bound
end FA1FLine
