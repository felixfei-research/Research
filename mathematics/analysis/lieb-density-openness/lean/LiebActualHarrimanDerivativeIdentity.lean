import LiebActualHarrimanKinetic

/-! Differentiating the first actual Slater column along a real path,
and integrating its squared derivative against the actual tail product
measure, gives the original one-orbital kinetic identity. -/
open Set Filter MeasureTheory Complex Equiv Equiv.Perm
open scoped Topology BigOperators ComplexConjugate
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_slater_head_derivative
    {X : Type*} {n : ℕ} (u : Fin (n+1)→X→ℂ) (p : ℝ→X) (t : ℝ)
    (w : Fin (n+1)→ℂ) (Y : Fin n→X)
    (h : ∀ k,HasDerivAt (fun t=>u k (p t)) (w k) t) :
    HasDerivAt (fun t=>rawSlater u (Fin.cons (p t) Y)) (changedHeadSlater u w Y) t := by
  classical
  let g (σ : Equiv.Perm (Fin (n+1))) (t : ℝ) :=
    permSignC σ*(u (σ 0) (p t)*(∏ j : Fin n,u (σ j.succ) (Y j)))
  let d (σ : Equiv.Perm (Fin (n+1))) :=
    permSignC σ*(w (σ 0)*(∏ j : Fin n,u (σ j.succ) (Y j)))
  have hD (σ) : HasDerivAt (g σ) (d σ) t :=
    ((h (σ 0)).mul_const _).const_mul _
  have hSum := HasDerivAt.sum (u:=Finset.univ) (fun σ _=>hD σ)
  have hG : (fun t=>rawSlater u (Fin.cons (p t) Y)) =
      fun t=>∑ σ : Equiv.Perm (Fin (n+1)),g σ t := by
    funext t
    unfold rawSlater
    rw [Matrix.det_apply']
    simp [g,permSignC,Fin.prod_univ_succ]
  have hd : changedHeadSlater u w Y=∑ σ : Equiv.Perm (Fin (n+1)),d σ := by
    unfold changedHeadSlater
    rw [Matrix.det_apply']
    simp [d,permSignC,Fin.prod_univ_succ]
  rw [hG,hd]
  have hFun : (fun t=>∑ σ : Equiv.Perm (Fin (n+1)),g σ t)=(∑ σ : Equiv.Perm (Fin (n+1)),g σ) := by
    funext t
    rw [Finset.sum_apply]
  rw [hFun]
  exact hSum

theorem actual_scaled_changed_head_kinetic
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {n : ℕ}
    (u du : Fin (n+1)→X→ℂ)
    (hPair : ∀ k l,Integrable (fun x=>conj (u k x)*u l x) μ)
    (hOrth : ∀ k l,(∫ x,conj (u k x)*u l x ∂μ)=(if k=l then 1 else 0))
    (hDu : ∀ k,Integrable (fun x=>‖du k x‖^2) μ) (m : ℝ) (hm : 0≤m)
    (hI : Integrable (fun z : X×(Fin n→X)=>‖changedHeadSlater u (fun k=>du k z.1) z.2‖^2)
      (μ.prod (Measure.pi (fun _=>μ)))) :
    ((n+1 : ℕ):ℝ)*(∫ z : X×(Fin n→X),
      ‖(((Real.sqrt (m/(((n+1 : ℕ):ℝ)*((n+1).factorial:ℝ))) : ℝ):ℂ)*
        Complex.I^(-(((n+1)*n/2:ℕ):ℤ)))*changedHeadSlater u (fun k=>du k z.1) z.2‖^2
        ∂(μ.prod (Measure.pi (fun _=>μ)))) =
      (m/((n+1:ℕ):ℝ))*(∑ k,∫ x,‖du k x‖^2 ∂μ) := by
  let c := m/(((n+1 : ℕ):ℝ)*((n+1).factorial:ℝ))
  have hN : 0<((n+1:ℕ):ℝ) := by positivity
  have hF : 0<((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  have hc : 0≤c := div_nonneg hm (mul_nonneg hN.le hF.le)
  have hC : ‖((Real.sqrt c : ℝ):ℂ)*Complex.I^(-(((n+1)*n/2:ℕ):ℤ))‖^2=c := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      norm_zpow,Complex.norm_I,one_zpow,mul_one,Real.sq_sqrt hc]
  simp_rw [norm_mul,mul_pow]
  have hC' : (‖((Real.sqrt c : ℝ):ℂ)‖^2)*(‖Complex.I^(-(((n+1)*n/2:ℕ):ℤ))‖^2)=c := by
    rw [←mul_pow,←norm_mul,hC]
  change ((n+1:ℕ):ℝ)*(∫ z : X×(Fin n→X),
    ((‖((Real.sqrt c : ℝ):ℂ)‖^2)*(‖Complex.I^(-(((n+1)*n/2:ℕ):ℤ))‖^2))*
      ‖changedHeadSlater u (fun k=>du k z.1) z.2‖^2 ∂(μ.prod (Measure.pi (fun _=>μ))))=_
  rw [hC',integral_const_mul,integral_prod _ hI]
  have hTail : (fun x=>∫ Z : Fin n→X,‖changedHeadSlater u (fun k=>du k x) Z‖^2 ∂(Measure.pi (fun _=>μ)))=
    fun x=>(n.factorial:ℝ)*∑ k,‖du k x‖^2 := by
    funext x
    exact actual_slater_changed_head_integral μ u (fun k=>du k x) hPair hOrth
  rw [hTail,integral_const_mul,integral_finset_sum _ (fun k _=>hDu k)]
  have hFac : ((n+1).factorial:ℝ)=((n+1 : ℕ):ℝ)*(n.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hFn : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold c
  rw [hFac]
  field_simp [hN.ne',hFn.ne']

#print axioms actual_slater_head_derivative
#print axioms actual_scaled_changed_head_kinetic
end
end LiebFiniteSpinSewing
