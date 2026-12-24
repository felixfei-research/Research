import LiebActualHarrimanOrbitals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Genuine Slater determinant marginal: all off-diagonal permutation
pairs vanish by actual orthonormality and tail Fubini. The identical
Harriman orbital square amplitudes then supply the exact normalized
density of the pure determinant. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace LiebFiniteSpinSewing
noncomputable section

def rawSlater {X : Type*} {N : ℕ} (u : Fin N→X→ℂ) (x : Fin N→X) : ℂ :=
  (Matrix.of (fun k j=>u k (x j)) : Matrix (Fin N) (Fin N) ℂ).det

def permSignC {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign σ : ℤ):ℂ)

theorem actual_perm_sign_unit {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    conj (permSignC σ)*permSignC σ=1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [permSignC,h]

theorem actual_tail_permutation_separation {n : ℕ}
    (σ τ : Equiv.Perm (Fin (n+1))) (h : ∀ j : Fin n,σ j.succ=τ j.succ) :
    σ=τ := by
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ h i
  by_contra! hn
  let j := τ.symm (σ 0)
  have hj : j≠0 := by
    intro hz
    have hh : τ j=σ 0 := τ.apply_symm_apply _
    rw [hz] at hh
    exact hn hh.symm
  obtain ⟨k,hkJ⟩ := Fin.exists_succ_eq.mpr hj
  have hk : τ j=σ 0 := τ.apply_symm_apply _
  rw [←hkJ] at hk
  rw [←h k] at hk
  exact Fin.succ_ne_zero k (σ.injective hk)

theorem actual_slater_head_product_marginal
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {n : ℕ}
    (u : Fin (n+1)→X→ℂ) (A : X→ℝ)
    (hPair : ∀ k l,Integrable (fun x=>conj (u k x)*u l x) μ)
    (hOrth : ∀ k l,(∫ x,conj (u k x)*u l x ∂μ)=(if k=l then 1 else 0))
    (hAmp : ∀ k x,‖u k x‖^2=A x) (x : X) :
    (∫ Y : Fin n→X,‖rawSlater u (Fin.cons x Y)‖^2 ∂(Measure.pi (fun _=>μ)))=
      ((n+1).factorial:ℝ)*A x := by
  classical
  let ν : Measure (Fin n→X) := Measure.pi (fun _=>μ)
  let B (σ τ : Equiv.Perm (Fin (n+1))) : ℂ :=
    conj (permSignC σ)*permSignC τ*(conj (u (σ 0) x)*u (τ 0) x)
  let P (σ τ : Equiv.Perm (Fin (n+1))) (Y : Fin n→X) :=
    ∏ j : Fin n,conj (u (σ j.succ) (Y j))*u (τ j.succ) (Y j)
  let F (σ τ : Equiv.Perm (Fin (n+1))) (Y : Fin n→X) := B σ τ*P σ τ Y
  have hFI (σ τ) : Integrable (F σ τ) ν :=
    (Integrable.fin_nat_prod (fun j : Fin n=>hPair (σ j.succ) (τ j.succ))).const_mul _
  have he (Y : Fin n→X) : ((‖rawSlater u (Fin.cons x Y)‖^2 : ℝ):ℂ)=
      ∑ σ : Equiv.Perm (Fin (n+1)),∑ τ : Equiv.Perm (Fin (n+1)),F σ τ Y := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    unfold rawSlater
    rw [Matrix.det_apply']
    simp only [Matrix.of_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,map_sum,map_mul,map_prod]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    dsimp [F,B,P,permSignC]
    rw [Finset.prod_mul_distrib]
    ring
  have hIntegral (σ τ : Equiv.Perm (Fin (n+1))) :
      (∫ Y,F σ τ Y ∂ν)=if σ=τ then (A x:ℂ) else 0 := by
    unfold F P
    rw [integral_const_mul]
    have hprod := integral_fintype_prod_eq_prod (μ:=fun _ : Fin n=>μ)
      (fun j (y : X)=>conj (u (σ j.succ) y)*u (τ j.succ) y)
    change B σ τ*(∫ Y : Fin n→X,∏ j,conj (u (σ j.succ) (Y j))*u (τ j.succ) (Y j) ∂(Measure.pi (fun _=>μ)))=_
    rw [hprod]
    simp_rw [hOrth]
    by_cases ht : σ=τ
    · subst τ
      simp
      unfold B
      rw [actual_perm_sign_unit,one_mul,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hAmp]
    · have hdiff : ∃ j : Fin n,σ j.succ≠τ j.succ := by
        by_contra! h
        exact ht (actual_tail_permutation_separation σ τ h)
      obtain ⟨j,hj⟩ := hdiff
      have hz : (∏ j : Fin n,if σ j.succ=τ j.succ then (1:ℂ) else 0)=0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hz,mul_zero,if_neg ht]
  have hInt : (∫ Y : Fin n→X,((‖rawSlater u (Fin.cons x Y)‖^2:ℝ):ℂ) ∂ν)=
      ((n+1).factorial:ℂ)*(A x:ℂ) := by
    have hF : (fun Y : Fin n→X=>((‖rawSlater u (Fin.cons x Y)‖^2:ℝ):ℂ)) =
        fun Y=>∑ σ : Equiv.Perm (Fin (n+1)),∑ τ : Equiv.Perm (Fin (n+1)),F σ τ Y := funext he
    rw [hF,integral_finset_sum _ (fun σ _=>integrable_finset_sum _ (fun τ _=>hFI σ τ))]
    simp_rw [integral_finset_sum _ (fun τ _=>hFI _ τ),hIntegral]
    simp [Fintype.card_perm,nsmul_eq_mul]
  rw [integral_complex_ofReal,←Complex.ofReal_natCast,←Complex.ofReal_mul] at hInt
  exact_mod_cast hInt

def normalizedHarrimanSlater {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (n : ℕ)
    (f : ℝ×Y→ℝ) (X : Fin (n+1)→ℝ×Y) : ℂ :=
  ((Real.sqrt (m/(((n+1 : ℕ):ℝ)*((n+1).factorial:ℝ))) : ℝ):ℂ)*
    Complex.I^(-( ((n+1)*n/2 : ℕ):ℤ))*rawSlater (harrimanOrbital a m (n+1) f) X

theorem actual_normalized_harriman_slater_density
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (a : ℝ→ℝ) (m : ℝ) (hm : 0<m) (ha : Continuous a)
    (hI : Integrable (fun t=>(a t)^2)) (hMass : (∫ t,(a t)^2)=m)
    (n : ℕ) (f : ℝ×Y→ℝ) (hFm : Measurable f)
    (hf : Integrable (fun x=>(f x)^2) (volume.prod ν))
    (hMarg : ∀ᵐ t ∂volume,(∫ y,(f (t,y))^2 ∂ν)=(a t)^2)
    (x : ℝ×Y) :
    ((n+1 : ℕ):ℝ)*(∫ Z : Fin n→ℝ×Y,‖normalizedHarrimanSlater a m n f (Fin.cons x Z)‖^2
      ∂(Measure.pi (fun _=>volume.prod ν)))=(f x)^2 := by
  let u := harrimanOrbital a m (n+1) f
  have hO (k l : Fin (n+1)) := actual_harriman_orthonormality ν a m hm ha hI hMass (n+1) f hFm hf hMarg k l
  have h := actual_slater_head_product_marginal (volume.prod ν) u (fun x=>(f x)^2/m)
    (fun k l=>(hO k l).1) (fun k l=>(hO k l).2) (actual_harriman_orbital_norm a m hm (n+1) f) x
  have hfac : 0<((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  have hN : 0<((n+1 : ℕ):ℝ) := by positivity
  let c := m/(((n+1 : ℕ):ℝ)*((n+1).factorial:ℝ))
  have hc : 0≤c := div_nonneg hm.le (mul_nonneg hN.le hfac.le)
  have hEq : (fun Z : Fin n→ℝ×Y=>‖normalizedHarrimanSlater a m n f (Fin.cons x Z)‖^2) =
      fun Z=>c*‖rawSlater u (Fin.cons x Z)‖^2 := by
    funext Z
    unfold normalizedHarrimanSlater
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      norm_zpow,Complex.norm_I,one_zpow,mul_one,mul_pow]
    change (Real.sqrt c)^2*‖rawSlater u (Fin.cons x Z)‖^2=_
    rw [Real.sq_sqrt hc]
  rw [hEq,integral_const_mul,h]
  unfold c
  field_simp [hm.ne',hfac.ne',hN.ne']

#print axioms actual_perm_sign_unit
#print axioms actual_tail_permutation_separation
#print axioms actual_slater_head_product_marginal
#print axioms actual_normalized_harriman_slater_density
end
end LiebFiniteSpinSewing
