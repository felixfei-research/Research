import FrohlichActualRankOnePauliOrthogonality

noncomputable section
set_option maxHeartbeats 1100000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E : Type*} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem compact_finset_sum_local {κ' X:Type*}[TopologicalSpace X][R1Space X]
    (s:Finset κ')(f:κ'→X→E)(hf:∀ i∈s,HasCompactSupport (f i)):
    HasCompactSupport (fun X=>∑ i∈s,f i X):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasCompactSupport.zero:HasCompactSupport (0:X→E))
  | insert a s ha ih =>
    have h1:=hf a (Finset.mem_insert_self _ _)
    have h2:=ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1.add h2

theorem orbital_projection_pairing_diagonal (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hn:∫ y,g y^2=1)
    (hu:Continuous u)(huc:HasCompactSupport u):
    (∫ X,inner ℝ (u X) (actualOrbitalProjection i g u X) ∂particleVolume κ)=
      ∫ X,‖actualOrbitalProjection i g u X‖^2 ∂particleVolume κ := by
  have H:=actual_orbital_projection_symmetric i g u (actualOrbitalProjection i g u) hg hgc hu huc
    (actual_orbital_projection_continuous i g u hg hgc hu huc)
    (actual_orbital_projection_compact i g u hgc huc)
  simp_rw [actual_orbital_projection_idempotent i g u hn,real_inner_self_eq_norm_sq] at H
  exact H.symm

theorem orbital_projection_pairing_offdiag (i j:κ)(hij:i≠j)
    (g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)(huc:HasCompactSupport u)
    (hanti:∀ X,u (X∘Equiv.swap i j)=-u X):
    (∫ X,inner ℝ (actualOrbitalProjection i g u X) (actualOrbitalProjection j g u X)
      ∂particleVolume κ)=0 := by
  have H:=actual_orbital_projection_symmetric j g u (actualOrbitalProjection i g u) hg hgc hu huc
    (actual_orbital_projection_continuous i g u hg hgc hu huc)
    (actual_orbital_projection_compact i g u hgc huc)
  simp_rw [actual_orbital_double_projection_zero i j hij g u hg hgc hu hanti,inner_zero_right,integral_zero] at H
  simpa only [real_inner_comm] using H

/-- Literal finite-particle Pauli occupation: one normalized spatial
orbital occupies at most one particle within any set of equal-species
coordinates. The ancillary Hilbert multiplicity never enters this bound. -/
theorem actual_pauli_one_orbital (s:Finset κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hn:∫ y,g y^2=1)
    (hu:Continuous u)(huc:HasCompactSupport u)
    (hanti:∀ i∈s,∀ j∈s,i≠j→∀ X,u (X∘Equiv.swap i j)=-u X):
    (∑ i∈s,∫ X,‖actualOrbitalProjection i g u X‖^2 ∂particleVolume κ)
      ≤ ∫ X,‖u X‖^2 ∂particleVolume κ:=by
  let P:=fun i=>actualOrbitalProjection i g u
  let V:=fun X:κ→PhysSpace=>∑ i∈s,P i X
  let μ:=particleVolume κ
  have hPc(i:κ):Continuous (P i):=actual_orbital_projection_continuous i g u hg hgc hu huc
  have hPk(i:κ):HasCompactSupport (P i):=actual_orbital_projection_compact i g u hgc huc
  have hVc:Continuous V:=continuous_finset_sum s (fun i _=>hPc i)
  have hVk:HasCompactSupport V:=compact_finset_sum_local s P (fun i _=>hPk i)
  have hU:Integrable (fun X=>‖u X‖^2) μ:=hu.norm.pow 2 |>.integrable_of_hasCompactSupport
    (huc.norm.comp_left (g:=fun x:ℝ=>x^2) (by norm_num))
  have hV:Integrable (fun X=>‖V X‖^2) μ:=hVc.norm.pow 2 |>.integrable_of_hasCompactSupport
    (hVk.norm.comp_left (g:=fun x:ℝ=>x^2) (by norm_num))
  have hUP:∀ i:κ,Integrable (fun X=>inner ℝ (u X) (P i X)) μ:=by
    intro i
    simpa only [P,μ,real_inner_comm] using actual_orbital_pairing_integrable i g u u hg hgc hu huc hu
  have hPP:∀ i j:κ,Integrable (fun X=>inner ℝ (P i X) (P j X)) μ:=
    fun i j=>actual_orbital_pairing_integrable i g u (P j) hg hgc hu huc (hPc j)
  have hUV:Integrable (fun X=>inner ℝ (u X) (V X)) μ:=by
    unfold V
    simp_rw [inner_sum]
    exact integrable_finset_sum _ (fun i _=>hUP i)
  have I1:(∫ X,inner ℝ (u X) (V X) ∂μ)=∑ i∈s,∫ X,‖P i X‖^2 ∂μ:=by
    unfold V
    simp_rw [inner_sum]
    rw [integral_finset_sum _ (fun i _=>hUP i)]
    exact Finset.sum_congr rfl (fun i _=>orbital_projection_pairing_diagonal i g u hg hgc hn hu huc)
  have I2:(∫ X,‖V X‖^2 ∂μ)=∑ i∈s,∫ X,‖P i X‖^2 ∂μ:=by
    simp_rw [←real_inner_self_eq_norm_sq (V _)]
    unfold V
    simp_rw [sum_inner,inner_sum]
    rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hPP i j))]
    simp_rw [integral_finset_sum _ (fun j _=>hPP _ j)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp only [real_inner_self_eq_norm_sq]
    · intro j hj hji
      exact orbital_projection_pairing_offdiag i j hji.symm g u hg hgc hu huc (hanti i hi j hj hji.symm)
    · intro H
      exact False.elim (H hi)
  have Hnonneg:0≤∫ X,‖u X-V X‖^2 ∂μ:=integral_nonneg (fun X=>sq_nonneg _)
  simp_rw [norm_sub_sq_real] at Hnonneg
  change 0≤ ∫ X,((fun X=>‖u X‖^2)-(fun X=>2*inner ℝ (u X) (V X))) X+‖V X‖^2 ∂μ at Hnonneg
  rw [integral_add (hU.sub (hUV.const_mul 2)) hV] at Hnonneg
  change 0≤(∫ X,‖u X‖^2-2*inner ℝ (u X) (V X) ∂μ)+(∫ X,‖V X‖^2 ∂μ) at Hnonneg
  rw [integral_sub hU (hUV.const_mul 2),integral_const_mul,I1,I2] at Hnonneg
  change (∑ i∈s, ∫ X,‖P i X‖^2 ∂μ)≤∫ X,‖u X‖^2 ∂μ
  linarith

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_pauli_one_orbital
