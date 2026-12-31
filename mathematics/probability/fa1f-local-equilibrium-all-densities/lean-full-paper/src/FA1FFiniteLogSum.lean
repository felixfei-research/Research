import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace FA1FLine

theorem finite_log_sum {X : Type*} [Fintype X] (a b : X→ℝ)
    (ha : ∀ x,0≤a x) (hb : ∀ x,0≤b x)
    (hzero : ∀ x,b x=0→a x=0) :
    (∑ x,a x)*Real.log (∑ x,a x) - (∑ x,a x)*Real.log (∑ x,b x) ≤
      ∑ x,(a x*Real.log (a x)-a x*Real.log (b x)) := by
  let A := ∑ x,a x
  let B := ∑ x,b x
  have B0 : 0≤B := Finset.sum_nonneg fun x _=>hb x
  have A0 : 0≤A := Finset.sum_nonneg fun x _=>ha x
  by_cases HB : B=0
  · have hb0 (x : X) : b x=0 :=
      le_antisymm ((Finset.single_le_sum (f:=b) (fun y _=>hb y)
        (Finset.mem_univ x)).trans_eq HB) (hb x)
    have ha0 : ∀ x,a x=0 := fun x=>hzero x (hb0 x)
    simp [ha0,hb0]
  have Bp : 0<B := lt_of_le_of_ne B0 (Ne.symm HB)
  let w (x : X) := b x/B
  let f (x : X) := a x/b x
  have hw : ∀ x,0≤w x := fun x=>div_nonneg (hb x) B0
  have hf : ∀ x,0≤f x := fun x=>div_nonneg (ha x) (hb x)
  have Hsum : ∑ x,w x=1 := by dsimp [w];rw [←Finset.sum_div];exact div_self HB
  have hmul (x : X) : b x*f x=a x := by
    by_cases H : b x=0
    · simp [H,hzero x H]
    · dsimp [f];field_simp
  have E : ∑ x,w x • f x = A/B := by
    dsimp only [w,smul_eq_mul,A]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl;intro x _
    rw [div_mul_eq_mul_div,hmul]
  have J := Real.convexOn_mul_log.map_sum_le (t:=Finset.univ) (w:=w) (p:=f)
      (fun x _=>hw x) Hsum (fun x _=>hf x)
  rw [E] at J
  have L : B*((A/B)*Real.log (A/B))=A*Real.log A-A*Real.log B := by
    by_cases HA : A=0
    · simp [HA]
    · rw [Real.log_div HA HB];field_simp <;> ring
  have R : B*(∑ x,w x • (f x*Real.log (f x))) =
      ∑ x,(a x*Real.log (a x)-a x*Real.log (b x)) := by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _
    by_cases H : b x=0
    · simp [w,f,H,hzero x H]
    by_cases HX : a x=0
    · simp [w,f,HX]
    dsimp [w,f,smul_eq_mul]
    rw [Real.log_div HX H]
    field_simp
    <;> ring
  have K := mul_le_mul_of_nonneg_left J B0
  rw [L,R] at K
  exact K

theorem weighted_log_rescale (r x y : ℝ) (hr : 0≤r) (hx : 0≤x) (hy : 0≤y)
    (hzero : y=0→x=0) :
    (r*x)*Real.log (r*x)-(r*x)*Real.log (r*y) =
      r*(x*Real.log x-x*Real.log y) := by
  by_cases hr0 : r=0
  · simp [hr0]
  by_cases hx0 : x=0
  · simp [hx0]
  have hy0 : y≠0 := fun h=>hx0 (hzero h)
  rw [Real.log_mul hr0 hx0,Real.log_mul hr0 hy0]
  ring

#print axioms finite_log_sum
#print axioms weighted_log_rescale
end FA1FLine
