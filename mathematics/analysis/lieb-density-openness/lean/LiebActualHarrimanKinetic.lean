import LiebActualHarrimanRealState
import Mathlib.GroupTheory.Perm.Fin

/-! Exact first-coordinate kinetic determinant identity, after replacing
the first column by actual orbital derivative values. The count of
permutations with a given first orbital is n!, proved via decomposeFin.
No kinetic integral is assumed. -/
open Set Filter MeasureTheory Complex Equiv Equiv.Perm
open scoped Topology BigOperators ComplexConjugate
namespace LiebFiniteSpinSewing
noncomputable section

def changedHeadSlater {X : Type*} {n : ℕ}
    (u : Fin (n+1)→X→ℂ) (w : Fin (n+1)→ℂ) (Y : Fin n→X) : ℂ :=
  (Matrix.of (fun k j=>Fin.cases (w k) (fun l=>u k (Y l)) j) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).det

theorem actual_slater_changed_head_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {n : ℕ}
    (u : Fin (n+1)→X→ℂ) (w : Fin (n+1)→ℂ)
    (hPair : ∀ k l,Integrable (fun x=>conj (u k x)*u l x) μ)
    (hOrth : ∀ k l,(∫ x,conj (u k x)*u l x ∂μ)=(if k=l then 1 else 0))
     :
    (∫ Y : Fin n→X,‖changedHeadSlater u w Y‖^2 ∂(Measure.pi (fun _=>μ)))=
      (n.factorial:ℝ)*(∑ k,‖w k‖^2) := by
  classical
  let ν : Measure (Fin n→X) := Measure.pi (fun _=>μ)
  let B (σ τ : Equiv.Perm (Fin (n+1))) : ℂ :=
    conj (permSignC σ)*permSignC τ*(conj (w (σ 0))*w (τ 0))
  let P (σ τ : Equiv.Perm (Fin (n+1))) (Y : Fin n→X) :=
    ∏ j : Fin n,conj (u (σ j.succ) (Y j))*u (τ j.succ) (Y j)
  let F (σ τ : Equiv.Perm (Fin (n+1))) (Y : Fin n→X) := B σ τ*P σ τ Y
  have hFI (σ τ) : Integrable (F σ τ) ν :=
    (Integrable.fin_nat_prod (fun j : Fin n=>hPair (σ j.succ) (τ j.succ))).const_mul _
  have he (Y : Fin n→X) : ((‖changedHeadSlater u w Y‖^2 : ℝ):ℂ)=
      ∑ σ : Equiv.Perm (Fin (n+1)),∑ τ : Equiv.Perm (Fin (n+1)),F σ τ Y := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    unfold changedHeadSlater
    rw [Matrix.det_apply']
    simp only [Matrix.of_apply,Fin.prod_univ_succ,Fin.cases_zero,Fin.cases_succ,map_sum,map_mul,map_prod]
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
      (∫ Y,F σ τ Y ∂ν)=if σ=τ then ((‖w (σ 0)‖^2:ℝ):ℂ) else 0 := by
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
      rw [actual_perm_sign_unit,one_mul,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    · have hdiff : ∃ j : Fin n,σ j.succ≠τ j.succ := by
        by_contra! h
        exact ht (actual_tail_permutation_separation σ τ h)
      obtain ⟨j,hj⟩ := hdiff
      have hz : (∏ j : Fin n,if σ j.succ=τ j.succ then (1:ℂ) else 0)=0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hz,mul_zero,if_neg ht]
  have hInt : (∫ Y : Fin n→X,((‖changedHeadSlater u w Y‖^2:ℝ):ℂ) ∂ν)=
      (n.factorial:ℂ)*(∑ k,((‖w k‖^2:ℝ):ℂ)) := by
    have hF : (fun Y : Fin n→X=>((‖changedHeadSlater u w Y‖^2:ℝ):ℂ)) =
        fun Y=>∑ σ : Equiv.Perm (Fin (n+1)),∑ τ : Equiv.Perm (Fin (n+1)),F σ τ Y := funext he
    rw [hF,integral_finset_sum _ (fun σ _=>integrable_finset_sum _ (fun τ _=>hFI σ τ))]
    simp_rw [integral_finset_sum _ (fun τ _=>hFI _ τ),hIntegral]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [←Equiv.sum_comp (Equiv.Perm.decomposeFin.symm) (fun σ=>((‖w (σ 0)‖^2:ℝ):ℂ))]
    simp only [Equiv.Perm.decomposeFin_symm_apply_zero,Fintype.sum_prod_type]
    simp [Fintype.card_perm,nsmul_eq_mul,←Finset.mul_sum]
  rw [integral_complex_ofReal,←Complex.ofReal_natCast,←Complex.ofReal_sum,←Complex.ofReal_mul] at hInt
  exact_mod_cast hInt


#print axioms actual_slater_changed_head_integral
end
end LiebFiniteSpinSewing
