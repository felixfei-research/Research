import CDBipHankel
import CDBipSupport
import Mathlib.Data.Nat.Choose.Sum

open Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

def weight (n : ℕ) (i : Fin (n+1)) : ℝ := Real.sqrt ((n.choose i.val):ℝ)

theorem weight_pos (n : ℕ) (i : Fin (n+1)) : 0 < weight n i := by
  unfold weight
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.choose_pos (by have := i.isLt; omega)

def symVec (n : ℕ) (u v : ℂ) (i : Fin (n+1)) : ℂ :=
  (weight n i:ℂ) * (u^(n-i.val)*v^i.val)

theorem symVec_norm (n : ℕ) (u v : ℂ) :
    ∑ i, Complex.normSq (symVec n u v i) = (Complex.normSq u+Complex.normSq v)^n := by
  conv_rhs => rw [add_comm, add_pow, ←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [symVec, map_mul, map_pow, Complex.normSq_ofReal]
  have hw : weight n i * weight n i = ((n.choose i.val):ℝ) := by
    rw [←pow_two]
    exact Real.sq_sqrt (by positivity)
  rw [hw]
  ring

def count {r s : ℕ} (h : r+s=4) (i : Fin (r+1)) (j : Fin (s+1)) : Fin 5 :=
  ⟨i.val+j.val,by have hi := i.isLt; have hj := j.isLt; omega⟩

def Wvec {r s : ℕ} (h : r+s=4) (c : Fin 5→ℂ) (ij : Fin (r+1)×Fin (s+1)) : ℂ :=
  (weight r ij.1:ℂ)*(weight s ij.2:ℂ)*c (count h ij.1 ij.2)

theorem words_split (r s : ℕ) (h : r+s=4) (u v : ℂ) (i : Fin (r+1)) (j : Fin (s+1)) :
    symVec r u v i * symVec s u v j = Wvec h (fun k=>binomialPower u v k.val) (i,j) := by
  have ha : r-i.val + (s-j.val) = 4 - (i.val+j.val) := by have hi := i.isLt; have hj := j.isLt; omega
  unfold symVec Wvec count binomialPower
  change _ = (weight r i:ℂ)*(weight s j:ℂ)*(u^(4-(i.val+j.val))*v^(i.val+j.val))
  rw [←ha,pow_add,pow_add]
  ring

theorem weighted_hankel_one_three (a : Fin 2 →ℂ) (b : Fin 4→ℂ)
    (c : Fin 5→ℂ) (h : ∀ i j, a i*b j = Wvec (by decide : 1+3=4) c (i,j)) :
    ∃ u v d : ℂ, ∀ i j, a i*b j = d*(symVec 1 u v i*symVec 3 u v j) := by
  let a' := fun i=>a i/(weight 1 i:ℂ)
  let b' := fun i=>b i/(weight 3 i:ℂ)
  have hA (i : Fin 2) : (weight 1 i:ℂ)≠0 := by exact_mod_cast (weight_pos 1 i).ne'
  have hB (j : Fin 4) : (weight 3 j:ℂ)≠0 := by exact_mod_cast (weight_pos 3 j).ne'
  have h' (i j) : a' i * b' j=c (count (by decide : 1+3=4) i j) := by
    simp only [a',b']
    rw [div_mul_div_comm,h]
    unfold Wvec
    field_simp [hA i,hB j]
  obtain ⟨u,v,d,hC⟩ := product_hankel_matrix_one_three a' b' c h'
  refine ⟨u,v,d,?_⟩
  intro i j
  rw [h,words_split 1 3 (by decide),Wvec,Wvec,hC]
  ring

theorem weighted_hankel_two_two (a b : Fin 3→ℂ)
    (c : Fin 5→ℂ) (h : ∀ i j, a i*b j = Wvec (by decide : 2+2=4) c (i,j)) :
    ∃ u v d : ℂ, ∀ i j, a i*b j = d*(symVec 2 u v i*symVec 2 u v j) := by
  let a' := fun i=>a i/(weight 2 i:ℂ)
  let b' := fun i=>b i/(weight 2 i:ℂ)
  have hA (i : Fin 3) : (weight 2 i:ℂ)≠0 := by exact_mod_cast (weight_pos 2 i).ne'
  have h' (i j) : a' i * b' j=c (count (by decide : 2+2=4) i j) := by
    simp only [a',b']
    rw [div_mul_div_comm,h]
    unfold Wvec
    field_simp [hA i,hA j]
  obtain ⟨u,v,d,hC⟩ := product_hankel_matrix_two_two a' b' c h'
  refine ⟨u,v,d,?_⟩
  intro i j
  rw [h,words_split 2 2 (by decide),Wvec,Wvec,hC]
  ring

#print axioms weighted_hankel_one_three
#print axioms weighted_hankel_two_two
end CDBipartite
