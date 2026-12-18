import WilsonGauge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace WilsonTorus
noncomputable section

def deltaPlaquette (a b : ℕ) (x y : ℕ) : ℝ :=
  ((if x=a then 1 else 0)*(if y=b then 1 else 0))-
  ((if x=0 then 1 else 0)*(if y=0 then 1 else 0))

theorem partialSum_delta (a k : ℕ) :
    partialSum (fun i => if i=a then (1:ℝ) else 0) k =
      if a<k then 1 else 0 := by
  simp [partialSum,Finset.sum_ite_eq',Finset.mem_range]

theorem deltaPlaquette_prefix (a b x y : ℕ) :
    partialSum (fun t => deltaPlaquette a b t y) x =
      (if a<x then 1 else 0)*(if y=b then 1 else 0)-
      (if 0<x then 1 else 0)*(if y=0 then 1 else 0) := by
  unfold deltaPlaquette
  rw [partialSum_sub]
  unfold partialSum
  simp only [← Finset.sum_mul]
  simp [Finset.sum_ite_eq',Finset.mem_range]

theorem deltaPlaquette_row (L a b y : ℕ) (hL : 0<L) (ha : a<L) :
    row L (deltaPlaquette a b) y = (if y=b then 1 else 0)-(if y=0 then 1 else 0) := by
  unfold row
  rw [deltaPlaquette_prefix]
  simp [hL,ha]

theorem deltaPlaquette_total (L a b : ℕ) (hL : 0<L) (ha : a<L) (hb : b<L) :
    partialSum (row L (deltaPlaquette a b)) L = 0 := by
  rw [funext (fun y => deltaPlaquette_row L a b y hL ha)]
  rw [partialSum_sub,partialSum_delta,partialSum_delta]
  simp [hL,hb]

theorem actual_unit_plaquette_lift (L a b : ℕ) (hL : 0<L) (ha : a<L) (hb : b<L) :
    let H := hField L (deltaPlaquette a b) 0
    let V := vField L (deltaPlaquette a b) 0
    (∀ x y, x<L → y<L → curl L H V x y = deltaPlaquette a b x y) ∧
    periodH L H = 0 ∧ periodV L V = 0 ∧
    ∀ x y, |H x y| ≤ 1 ∧ |V x y| ≤ 1 := by
  dsimp
  refine ⟨fun x y hx hy => curl_lift _ _ _ _ _ _ hx hy
      (deltaPlaquette_total L a b hL ha hb),periodH_lift _ _ _ hL,periodV_lift _ _ _ hL,?_⟩
  intro x y
  constructor
  · unfold hField
    rw [funext (fun z => deltaPlaquette_row L a b z hL ha)]
    rw [partialSum_sub,partialSum_delta,partialSum_delta]
    repeat split <;> norm_num
  · unfold vField
    rw [deltaPlaquette_prefix]
    repeat split <;> norm_num

theorem actual_unit_period_lifts (L : ℕ) (hL : 0<L)
    (p q : ℝ) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    let Z : ℕ → ℕ → ℝ := fun _ _ => 0
    let H := hField L Z p
    let V := vField L Z q
    (∀ x y, x<L → y<L → curl L H V x y = 0) ∧
    periodH L H = p ∧ periodV L V = q ∧
    ∀ x y, |H x y| ≤ 1 ∧ |V x y| ≤ 1 := by
  dsimp
  refine ⟨fun x y hx hy => curl_lift _ _ _ _ _ _ hx hy (by simp [partialSum,row]),
    periodH_lift _ _ _ hL,periodV_lift _ _ _ hL,?_⟩
  intro x y
  constructor
  · unfold hField
    simp only [row,partialSum,Finset.sum_const_zero,sub_zero]
    split <;> norm_num [hp]
  · unfold vField
    simp only [partialSum,Finset.sum_const_zero,zero_add]
    split <;> norm_num [hq]

#print axioms actual_unit_plaquette_lift
#print axioms actual_unit_period_lifts
end
end WilsonTorus

namespace WilsonTorus
open scoped BigOperators

/-- Norm control for actual coordinate-wise bounded edge lifts. -/
theorem squaredSum_directional_le {I J : Type*} [Fintype I] [Fintype J]
    (lift : I → J → ℝ) (g : J → ℝ) (hb : ∀ i j, |lift i j| ≤ 1) :
    (∑ i, (∑ j, lift i j*g j)^2) ≤
      ((Fintype.card I * Fintype.card J : ℕ):ℝ) * ∑ j, (g j)^2 := by
  classical
  let C : ℝ := Fintype.card J
  have h (i : I) : (∑ j, lift i j*g j)^2 ≤ C * ∑ j, (g j)^2 := by
    have hC := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (lift i) g
    have hn : (∑ j, (lift i j)^2) ≤ C := by
      calc
        _ ≤ ∑ _ : J, (1:ℝ) := Finset.sum_le_sum fun j _ => by
          have H := abs_le.mp (hb i j)
          nlinarith only [H.1,H.2,mul_nonneg (sub_nonneg.mpr H.2) (show 0 ≤ 1+lift i j by linarith [H.1])]
        _ = _ := by simp [C]
    exact hC.trans (mul_le_mul_of_nonneg_right hn (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ _ : I, C * ∑ j, (g j)^2 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [C,mul_assoc]

#print axioms squaredSum_directional_le
end WilsonTorus
