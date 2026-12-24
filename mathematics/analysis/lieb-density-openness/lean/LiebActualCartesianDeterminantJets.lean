import LiebActualCartesianHarrimanWeakOrbitals
import LiebActualDeterminantStrong

/-! Literal finite Slater determinant compact approximation and derivative
at every particle and every physical coordinate. All configurations are
actual finite products of Euclidean spaces. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing

theorem actual_tensor_compact_support
    {X : Type*} [TopologicalSpace X] [T2Space X] {N : ℕ}
    (u : Fin N→X→ℂ) (hK : ∀ i,HasCompactSupport (u i)) :
    HasCompactSupport (fun x : Fin N→X=>∏ i,u i (x i)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi (fun i=>(hK i).isCompact))
  intro x hx
  intro i hi
  apply subset_closure
  rw [Function.mem_support]
  intro he
  exact (Function.mem_support.mp hx) (Finset.prod_eq_zero (Finset.mem_univ i) he)

theorem actual_column_slater_compact_support
    {X : Type*} [TopologicalSpace X] [T2Space X] {N : ℕ}
    (u : Fin N→Fin N→X→ℂ) (hK : ∀ j k,HasCompactSupport (u j k)) :
    HasCompactSupport (columnSlater u) := by
  classical
  let F (σ : Equiv.Perm (Fin N)) (x : Fin N→X) := permSignC σ*(∏ j,u j (σ j) (x j))
  have hF (σ) : HasCompactSupport (F σ) :=
    (actual_tensor_compact_support (fun j=>u j (σ j)) (fun j=>hK j (σ j))).mul_left
  have hSum (B : Finset (Equiv.Perm (Fin N))) : HasCompactSupport (fun x=>∑ σ∈B,F σ x) := by
    induction B using Finset.induction_on with
    | empty =>
      apply HasCompactSupport.of_support_subset_isCompact (K:=∅) isCompact_empty
      simp [Function.support]
    | @insert σ B hn hB =>
      simpa only [Finset.sum_insert hn] using (hF σ).add hB
  have he : columnSlater u=(fun x=>∑ σ,F σ x) := by
    funext x
    unfold columnSlater
    rw [Matrix.det_apply']
    simp [F,permSignC]
  rw [he]
  exact hSum Finset.univ

theorem actual_column_slater_continuous
    {X : Type*} [TopologicalSpace X] {N : ℕ}
    (u : Fin N→Fin N→X→ℂ) (hu : ∀ j k,Continuous (u j k)) :
    Continuous (columnSlater u) := by
  unfold columnSlater
  apply Continuous.matrix_det
  exact continuous_pi fun k=>continuous_pi fun j=>(hu j k).comp (continuous_apply j)

theorem actual_slater_any_particle_derivative
    {X : Type*} {N : ℕ} (i : Fin (N+1))
    (u : Fin (N+1)→X→ℂ) (p : ℝ→X) (t : ℝ)
    (w : Fin (N+1)→ℂ) (Y : Fin N→X)
    (h : ∀ k,HasDerivAt (fun t=>u k (p t)) (w k) t) :
    HasDerivAt (fun t=>rawSlater u (i.insertNth (p t) Y))
      (columnSlater (fun j k x=>if j=i then w k else u k x) (i.insertNth (p t) Y)) t := by
  classical
  let g (σ : Equiv.Perm (Fin (N+1))) (t : ℝ) :=
    permSignC σ*(u (σ i) (p t)*(∏ j : Fin N,u (σ (i.succAbove j)) (Y j)))
  let d (σ : Equiv.Perm (Fin (N+1))) :=
    permSignC σ*(w (σ i)*(∏ j : Fin N,u (σ (i.succAbove j)) (Y j)))
  have hD (σ) : HasDerivAt (g σ) (d σ) t := ((h (σ i)).mul_const _).const_mul _
  have he (s : ℝ) : rawSlater u (i.insertNth (p s) Y)=∑ σ,g σ s := by
    unfold rawSlater
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Fin.prod_univ_succAbove _ i]
    simp [g,permSignC]
  have hd : columnSlater (fun j k x=>if j=i then w k else u k x) (i.insertNth (p t) Y)=∑ σ,d σ := by
    unfold columnSlater
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Fin.prod_univ_succAbove _ i]
    simp [d,permSignC,Fin.succAbove_ne]
  simp_rw [he,hd]
  convert (HasDerivAt.fun_sum (u:=Finset.univ) (fun σ _=>hD σ)) using 1

#print axioms actual_tensor_compact_support
#print axioms actual_column_slater_compact_support
#print axioms actual_column_slater_continuous
#print axioms actual_slater_any_particle_derivative
end LiebFiniteSpinSewing
