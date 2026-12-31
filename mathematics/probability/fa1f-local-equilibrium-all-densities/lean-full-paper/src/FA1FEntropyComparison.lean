import FA1FEntropyScalar

noncomputable section
open scoped BigOperators
namespace FA1FLine

private theorem weighted_centered_square {X : Type*} [Fintype X] (π f : X→ℝ)
    (hπ : ∑ x,π x=1) :
    ∑ x,π x*(f x-∑ y,π y*f y)^2 =
      (∑ x,π x*f x^2)-(∑ x,π x*f x)^2 := by
  let m := ∑ x,π x*f x
  calc
    _ = ∑ x, (π x*f x^2 - 2*m*(π x*f x)+π x*m^2) := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp [m]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,hπ]
      dsimp [m]; ring

private theorem normalized_weighted_entropy {X : Type*} [Fintype X] (π g : X→ℝ) (h : ℝ)
    (hh : 0≤h) (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1)
    (hg : ∀ x,0≤g x) (Hg : ∑ x,π x*g x^2=1)
    (hgmax : ∀ x,0<π x→g x≤Real.exp (h/2)) :
    ∑ x,π x*(g x^2*Real.log (g x^2)) ≤
        (4+2*h)*(1-(∑ x,π x*g x)^2) := by
  let a := ∑ x,π x*g x
  have a0 : 0≤a := Finset.sum_nonneg fun x _=>mul_nonneg (hπ x) (hg x)
  have Var0 : 0≤∑ x,π x*(g x-a)^2 :=
      Finset.sum_nonneg fun x _=>mul_nonneg (hπ x) (sq_nonneg _)
  have Va : 0≤1-a^2 := by
    simpa only [a,weighted_centered_square π g Hπ,Hg] using Var0
  have a1 : a≤1 := by nlinarith
  have S : ∑ x,π x*(g x^2*Real.log (g x^2)-g x^2+1) ≤
      ∑ x,π x*((2+h)*(g x-1)^2) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases H : 0<π x
    · exact mul_le_mul_of_nonneg_left (entropy_scalar_bound hh (hg x) (hgmax x H)) H.le
    · have Hx : π x=0 := le_antisymm (le_of_not_gt H) (hπ x)
      simp [Hx]
  have L : ∑ x,π x*(g x^2*Real.log (g x^2)-g x^2+1) =
      ∑ x,π x*(g x^2*Real.log (g x^2)) := by
    calc
      _ = ∑ x,(π x*(g x^2*Real.log (g x^2))-π x*g x^2+π x) :=
        Finset.sum_congr rfl fun x _=>by ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Hg,Hπ]; ring
  have R : ∑ x,π x*((2+h)*(g x-1)^2) = (4+2*h)*(1-a) := by
    calc
      _ = (2+h)*∑ x,(π x*g x^2-2*(π x*g x)+π x) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl;intro x _;ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Hg,Hπ]
        dsimp [a]; ring
  rw [L,R] at S
  exact S.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a0 (sub_nonneg.mpr a1)]) (by linarith))

theorem weighted_entropy_variance_comparison {X : Type*} [Fintype X] (π f : X→ℝ) (h : ℝ)
    (hh : 0≤h) (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1)
    (Hmin : ∀ x,0<π x→Real.exp (-h)≤π x) :
    (∑ x,π x*(f x^2*Real.log (f x^2))) -
        (∑ x,π x*f x^2)*Real.log (∑ x,π x*f x^2) ≤
      (4+2*h)*∑ x,π x*(f x-∑ y,π y*f y)^2 := by
  let M := ∑ x,π x*f x^2
  have M0 : 0≤M := Finset.sum_nonneg fun x _=>mul_nonneg (hπ x) (sq_nonneg _)
  by_cases H0 : M=0
  · have Hterm (x : X) : π x*f x^2=0 := by
      have HX : π x*f x^2≤M := Finset.single_le_sum
        (f:=fun x=>π x*f x^2) (fun y _=>mul_nonneg (hπ y) (sq_nonneg _)) (Finset.mem_univ x)
      exact le_antisymm (HX.trans_eq H0) (mul_nonneg (hπ x) (sq_nonneg _))
    have Z : ∑ x,π x*(f x^2*Real.log (f x^2)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [←mul_assoc,Hterm x,zero_mul]
    change _-M*Real.log M≤_
    rw [Z,H0,zero_mul,sub_zero]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun x _=>mul_nonneg (hπ x) (sq_nonneg _))
  have HM : 0<M := lt_of_le_of_ne M0 (Ne.symm H0)
  let s := Real.sqrt M
  have hs : 0<s := Real.sqrt_pos.2 HM
  have hs2 : s^2=M := Real.sq_sqrt M0
  let g (x : X) := |f x|/s
  have hg (x : X) : 0≤g x := div_nonneg (abs_nonneg _) hs.le
  have E (x : X) : M*g x^2=f x^2 := by
    dsimp [g]; rw [div_pow,sq_abs,hs2]; field_simp
  have Hg : ∑ x,π x*g x^2=1 := by
    apply (mul_left_cancel₀ HM.ne')
    rw [mul_one,Finset.mul_sum]
    unfold M
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_left_comm,E]
  have hgmax (x : X) (hx : 0<π x) : g x≤Real.exp (h/2) := by
    have A : π x*g x^2≤1 := (Finset.single_le_sum
      (f:=fun y=>π y*g y^2) (fun y _=>mul_nonneg (hπ y) (sq_nonneg _))
      (Finset.mem_univ x)).trans_eq Hg
    have B : Real.exp (-h)*g x^2≤1 :=
      (mul_le_mul_of_nonneg_right (Hmin x hx) (sq_nonneg _)).trans A
    have C := mul_le_mul_of_nonneg_left B (Real.exp_pos h).le
    rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,mul_one] at C
    have D : (Real.exp (h/2))^2=Real.exp h := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [←D] at C
    nlinarith [Real.exp_pos (h/2),hg x]
  have Hnorm := normalized_weighted_entropy π g h hh hπ Hπ hg Hg hgmax
  let a := ∑ x,π x*g x
  have a0 : 0≤a := Finset.sum_nonneg fun x _=>mul_nonneg (hπ x) (hg x)
  let b := ∑ x,π x*f x
  have ab : |b|≤s*a := by
    calc
      _ ≤ ∑ x,|π x*f x| := Finset.abs_sum_le_sum_abs ..
      _ = s*a := by
        dsimp [a]; rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _
        rw [abs_mul,abs_of_nonneg (hπ x),mul_left_comm]
        dsimp [g];field_simp
  have ab2 : b^2≤M*a^2 := by
    have P := pow_le_pow_left₀ (abs_nonneg b) ab 2
    rw [sq_abs,mul_pow,hs2] at P
    exact P
  have Escale (x : X) : f x^2*Real.log (f x^2) =
      M*(g x^2*Real.log (g x^2))+ f x^2*Real.log M := by
    by_cases g0 : g x=0
    · have f0 : f x^2=0 := by rw [←E x,g0];ring
      simp [g0,f0]
    · rw [←E x,Real.log_mul HM.ne' (pow_ne_zero 2 g0)]
      ring
  have L : ∑ x,π x*(f x^2*Real.log (f x^2)) =
      M*(∑ x,π x*(g x^2*Real.log (g x^2)))+M*Real.log M := by
    calc
      _ = ∑ x,(M*(π x*(g x^2*Real.log (g x^2)))+(π x*f x^2)*Real.log M) :=
        Finset.sum_congr rfl fun x _=>by rw [Escale];ring
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  rw [L,weighted_centered_square π f Hπ]
  change _-M*Real.log M≤(4+2*h)*(M-b^2)
  have Hscaled := mul_le_mul_of_nonneg_left Hnorm M0
  have Z : M*(1-a^2)≤M-b^2 := by linarith
  have Hcoef : 0≤4+2*h := by linarith
  calc
    _ = M*(∑ x,π x*(g x^2*Real.log (g x^2))) := by ring
    _ ≤ M*((4+2*h)*(1-a^2)) := Hscaled
    _ = (4+2*h)*(M*(1-a^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Z Hcoef

#print axioms weighted_entropy_variance_comparison
end FA1FLine
