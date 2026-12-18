import CDBipMonomial
import CDBipQubit

open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000
namespace CDBipartite

def lookup : ℕ → ℕ → ℕ → V25
  | 0,0,0 => monom000
  | 0,0,1 => monom001
  | 0,0,2 => monom002
  | 0,0,3 => monom003
  | 0,0,4 => monom004
  | 0,1,0 => monom010
  | 0,1,1 => monom011
  | 0,1,2 => monom012
  | 0,1,3 => monom013
  | 0,2,0 => monom020
  | 0,2,1 => monom021
  | 0,2,2 => monom022
  | 0,3,0 => monom030
  | 0,3,1 => monom031
  | 0,4,0 => monom040
  | 1,0,0 => monom100
  | 1,0,1 => monom101
  | 1,0,2 => monom102
  | 1,0,3 => monom103
  | 1,1,0 => monom110
  | 1,1,1 => monom111
  | 1,1,2 => monom112
  | 1,2,0 => monom120
  | 1,2,1 => monom121
  | 1,3,0 => monom130
  | 2,0,0 => monom200
  | 2,0,1 => monom201
  | 2,0,2 => monom202
  | 2,1,0 => monom210
  | 2,1,1 => monom211
  | 2,2,0 => monom220
  | 3,0,0 => monom300
  | 3,0,1 => monom301
  | 3,1,0 => monom310
  | 4,0,0 => monom400
  | _,_,_ => 0

private theorem lookup_00 (k : ℕ) (h : k≤4) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 0 0 k) (feat x y z)=x^0*y^0*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom000_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom001_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom002_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom003_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom004_eq x y z hS

private theorem lookup_01 (k : ℕ) (h : k≤3) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 0 1 k) (feat x y z)=x^0*y^1*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom010_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom011_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom012_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom013_eq x y z hS

private theorem lookup_02 (k : ℕ) (h : k≤2) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 0 2 k) (feat x y z)=x^0*y^2*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom020_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom021_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom022_eq x y z hS

private theorem lookup_03 (k : ℕ) (h : k≤1) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 0 3 k) (feat x y z)=x^0*y^3*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom030_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom031_eq x y z hS

private theorem lookup_04 (k : ℕ) (h : k≤0) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 0 4 k) (feat x y z)=x^0*y^4*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom040_eq x y z hS

private theorem lookup_10 (k : ℕ) (h : k≤3) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 1 0 k) (feat x y z)=x^1*y^0*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom100_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom101_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom102_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom103_eq x y z hS

private theorem lookup_11 (k : ℕ) (h : k≤2) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 1 1 k) (feat x y z)=x^1*y^1*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom110_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom111_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom112_eq x y z hS

private theorem lookup_12 (k : ℕ) (h : k≤1) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 1 2 k) (feat x y z)=x^1*y^2*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom120_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom121_eq x y z hS

private theorem lookup_13 (k : ℕ) (h : k≤0) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 1 3 k) (feat x y z)=x^1*y^3*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom130_eq x y z hS

private theorem lookup_20 (k : ℕ) (h : k≤2) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 2 0 k) (feat x y z)=x^2*y^0*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom200_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom201_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom202_eq x y z hS

private theorem lookup_21 (k : ℕ) (h : k≤1) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 2 1 k) (feat x y z)=x^2*y^1*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom210_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom211_eq x y z hS

private theorem lookup_22 (k : ℕ) (h : k≤0) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 2 2 k) (feat x y z)=x^2*y^2*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom220_eq x y z hS

private theorem lookup_30 (k : ℕ) (h : k≤1) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 3 0 k) (feat x y z)=x^3*y^0*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom300_eq x y z hS
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom301_eq x y z hS

private theorem lookup_31 (k : ℕ) (h : k≤0) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 3 1 k) (feat x y z)=x^3*y^1*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom310_eq x y z hS

private theorem lookup_40 (k : ℕ) (h : k≤0) (x y z : ℝ)
    (hS : SphereQuartic x y z) :
    pair25 (lookup 4 0 k) (feat x y z)=x^4*y^0*z^k := by
  interval_cases k
  · simpa only [lookup,pow_zero,pow_one,one_mul,mul_one] using monom400_eq x y z hS

private theorem lookup_0 (j k : ℕ) (h : j+k≤4) (x y z : ℝ) (hS : SphereQuartic x y z) :
    pair25 (lookup 0 j k) (feat x y z)=x^0*y^j*z^k := by
  have hj : j≤4 := by omega
  interval_cases j
  · exact lookup_00 k (by omega) x y z hS
  · exact lookup_01 k (by omega) x y z hS
  · exact lookup_02 k (by omega) x y z hS
  · exact lookup_03 k (by omega) x y z hS
  · exact lookup_04 k (by omega) x y z hS

private theorem lookup_1 (j k : ℕ) (h : j+k≤3) (x y z : ℝ) (hS : SphereQuartic x y z) :
    pair25 (lookup 1 j k) (feat x y z)=x^1*y^j*z^k := by
  have hj : j≤3 := by omega
  interval_cases j
  · exact lookup_10 k (by omega) x y z hS
  · exact lookup_11 k (by omega) x y z hS
  · exact lookup_12 k (by omega) x y z hS
  · exact lookup_13 k (by omega) x y z hS

private theorem lookup_2 (j k : ℕ) (h : j+k≤2) (x y z : ℝ) (hS : SphereQuartic x y z) :
    pair25 (lookup 2 j k) (feat x y z)=x^2*y^j*z^k := by
  have hj : j≤2 := by omega
  interval_cases j
  · exact lookup_20 k (by omega) x y z hS
  · exact lookup_21 k (by omega) x y z hS
  · exact lookup_22 k (by omega) x y z hS

private theorem lookup_3 (j k : ℕ) (h : j+k≤1) (x y z : ℝ) (hS : SphereQuartic x y z) :
    pair25 (lookup 3 j k) (feat x y z)=x^3*y^j*z^k := by
  have hj : j≤1 := by omega
  interval_cases j
  · exact lookup_30 k (by omega) x y z hS
  · exact lookup_31 k (by omega) x y z hS

private theorem lookup_4 (j k : ℕ) (h : j+k≤0) (x y z : ℝ) (hS : SphereQuartic x y z) :
    pair25 (lookup 4 j k) (feat x y z)=x^4*y^j*z^k := by
  have hj : j≤0 := by omega
  interval_cases j
  · exact lookup_40 k (by omega) x y z hS

theorem lookup_eq (i j k : ℕ) (h : i+j+k≤4) (x y z : ℝ) (hS : SphereQuartic x y z) :
    pair25 (lookup i j k) (feat x y z)=x^i*y^j*z^k := by
  have hi : i≤4 := by omega
  interval_cases i
  · exact lookup_0 j k (by omega) x y z hS
  · exact lookup_1 j k (by omega) x y z hS
  · exact lookup_2 j k (by omega) x y z hS
  · exact lookup_3 j k (by omega) x y z hS
  · exact lookup_4 j k (by omega) x y z hS

def affineAxes (x y z : ℝ) : Fin 4→ℝ := ![1,x,y,z]

def exponent (j a b c d : Fin 4) : ℕ :=
  ((if a=j then 1 else 0)+(if b=j then 1 else 0)+(if c=j then 1 else 0)+(if d=j then 1 else 0))

theorem exp_count (a b c d : Fin 4) : exponent 1 a b c d + exponent 2 a b c d + exponent 3 a b c d≤4 := by
  let f := fun i : Fin 4 => if i=1 then (1:ℕ) else 0
  let g := fun i : Fin 4 => if i=2 then (1:ℕ) else 0
  let h := fun i : Fin 4 => if i=3 then (1:ℕ) else 0
  have hx (i : Fin 4) : f i + g i + h i ≤ 1 := by fin_cases i <;> decide
  have h1 := hx a; have h2 := hx b; have h3 := hx c; have h4 := hx d
  change f a+f b+f c+f d+(g a+g b+g c+g d)+(h a+h b+h c+h d)≤4
  omega

theorem axes_product (a b c d : Fin 4) (x y z : ℝ) :
    affineAxes x y z a*affineAxes x y z b*affineAxes x y z c*affineAxes x y z d =
      x^(exponent 1 a b c d)*y^(exponent 2 a b c d)*z^(exponent 3 a b c d) := by
  have axis (i : Fin 4) : affineAxes x y z i =
      x^(if i=1 then 1 else 0)*y^(if i=2 then 1 else 0)*z^(if i=3 then 1 else 0) := by
    fin_cases i <;> norm_num [affineAxes,Fin.ext_iff]
  rw [axis a,axis b,axis c,axis d]
  simp only [exponent,pow_add]
  ring

def formVec (A B C D : Fin 4→ℝ) : V25 :=
  ∑ a, ∑ b, ∑ c, ∑ d, (A a * B b * C c * D d) •
    lookup (exponent 1 a b c d) (exponent 2 a b c d) (exponent 3 a b c d)

theorem pairing_flip (a b : V25) : pair25 a b=pair25 b a := by
  unfold pair25
  simp [mul_comm]

theorem formPair (A B C D : Fin 4→ℝ) (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 (formVec A B C D) (feat x y z)=
      (∑ a, A a*affineAxes x y z a)*(∑ b, B b*affineAxes x y z b)*
      (∑ c, C c*affineAxes x y z c)*(∑ d, D d*affineAxes x y z d) := by
  rw [pairing_flip]
  change (pairLinear (feat x y z)) (formVec A B C D)=_
  simp only [formVec,map_sum,map_smul,smul_eq_mul]
  simp_rw [show ∀ a b c d : Fin 4,
      pairLinear (feat x y z) (lookup (exponent 1 a b c d) (exponent 2 a b c d) (exponent 3 a b c d)) =
        affineAxes x y z a*affineAxes x y z b*affineAxes x y z c*affineAxes x y z d from by
    intro a b c d
    change pair25 (feat x y z) _=_
    rw [pairing_flip,lookup_eq _ _ _ (exp_count a b c d) x y z h,axes_product]]
  let F := fun i => A i*affineAxes x y z i
  let G := fun i => B i*affineAxes x y z i
  let J := fun i => C i*affineAxes x y z i
  let K := fun i => D i*affineAxes x y z i
  calc
    _ = ∑ a, ∑ b, ∑ c, ∑ d, F a*G b*J c*K d := by
      congr 1
      ext a
      congr 1
      ext b
      congr 1
      ext c
      congr 1
      ext d
      simp only [F,G,J,K]
      ring
    _ = _ := by
      change _= (∑ a,F a)*(∑ b,G b)*(∑ c,J c)*(∑ d,K d)
      simp_rw [←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul,
        ←Finset.mul_sum,←Finset.sum_mul]

#print axioms formPair
end CDBipartite
