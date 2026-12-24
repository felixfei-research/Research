import LiebActualPhysicalFillerSymmetry
import LiebActualHarrimanDerivativeIdentity

/-! Actual normalized changed-column squared integral on the full
physical configuration. A true measure-preserving particle
permutation reduces any column to the head; the exact orthonormal
determinant tail integral supplies the kinetic identity. -/
set_option maxHeartbeats 3400000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators ComplexConjugate
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)

theorem actual_permuted_changed_column (u du : Fin (N+1)→E→ℂ)
    (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) (x : X) :
    changedColumnSlater i u du (fun j=>x (σ j))=
      (actualRealPermutationSign σ:ℂ)*changedColumnSlater (σ i) u du x := by
  unfold changedColumnSlater columnSlater
  let A : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
    Matrix.of (fun k j=>if j=σ i then du k (x j) else u k (x j))
  have he : (Matrix.of (fun k j=>if j=i then du k (x (σ j)) else u k (x (σ j))) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)=A.submatrix id σ := by
    ext k j
    change (if j=i then du k (x (σ j)) else u k (x (σ j)))=
      (if σ j=σ i then du k (x (σ j)) else u k (x (σ j)))
    simp only [Equiv.apply_eq_iff_eq]
  simp only [ite_apply]
  rw [he,Matrix.det_permute']
  change (((Equiv.Perm.sign σ : ℤˣ):ℤ):ℂ)*A.det=(actualRealPermutationSign σ:ℂ)*A.det
  simp [actualRealPermutationSign]

theorem actual_permuted_changed_column_sq (u du : Fin (N+1)→E→ℂ)
    (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) (c : ℂ) (x : X) :
    ‖c*changedColumnSlater i u du (fun j=>x (σ j))‖^2=
      ‖c*changedColumnSlater (σ i) u du x‖^2 := by
  rw [actual_permuted_changed_column]
  rcases actual_real_permutation_sign_cases σ with h|h
  · simp [h]
  · simp [h,neg_mul,mul_neg,norm_neg]

theorem actual_permuted_changed_column_energy (u du : Fin (N+1)→E→ℂ)
    (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) (c : ℂ) :
    (∫ x : X,‖c*changedColumnSlater i u du x‖^2)=
      ∫ x : X,‖c*changedColumnSlater (σ i) u du x‖^2 := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (N+1)=>E) σ.symm
  have h := measurePreserving_piCongrLeft (fun _ : Fin (N+1)=>(volume : Measure E)) σ.symm
  have hE (x : X) : e x=fun j=>x (σ j) := by
    funext j
    simp [e,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply]
  have hI := h.integral_comp e.measurableEmbedding (fun x=>‖c*changedColumnSlater i u du x‖^2)
  change (∫ x : X,‖c*changedColumnSlater i u du (e x)‖^2)=_ at hI
  simp_rw [hE,actual_permuted_changed_column_sq] at hI
  exact hI.symm

theorem actual_changedColumn_head_cons (u du : Fin (N+1)→E→ℂ) (x : E) (y : Y) :
    changedColumnSlater 0 u du (Fin.cons x y)=changedHeadSlater u (fun k=>du k x) y := by
  unfold changedColumnSlater columnSlater changedHeadSlater
  congr 1
  ext k j
  refine Fin.cases ?_ (fun l=>?_) j
  · simp [Matrix.of_apply]
  · simp [Matrix.of_apply,Fin.succ_ne_zero]

theorem actual_physical_normalized_column_kinetic
    (m : ℝ) (hm : 0≤m) (u du : Fin (N+1)→E→ℂ)
    (hPair : ∀ k l,Integrable (fun x=>conj (u k x)*u l x))
    (hOrth : ∀ k l,(∫ x,conj (u k x)*u l x)=(if k=l then 1 else 0))
    (huM : ∀ k,Measurable (u k)) (hduM : ∀ k,Measurable (du k))
    (hu : ∀ k,MemLp (u k) 2) (hdu : ∀ k,MemLp (du k) 2) (i : Fin (N+1)) :
    ((N+1:ℕ):ℝ)*(∫ x : X,‖harrimanSlaterScale m N*changedColumnSlater i u du x‖^2)=
      (m/((N+1:ℕ):ℝ))*(∑ k,∫ x,‖du k x‖^2) := by
  let c := harrimanSlaterScale m N
  let e := actualPhysicalConsSplit N d
  have hp := actual_physical_cons_split_measure N d
  have hD (k) := (memLp_two_iff_integrable_sq_norm (hdu k).aestronglyMeasurable).mp (hdu k)
  have hC : MemLp (changedColumnSlater (0:Fin (N+1)) u du) 2 := by
    unfold changedColumnSlater
    apply actual_column_slater_memLp
    · intro j k
      by_cases h:j=0 <;> simp [h,huM,hduM]
    · intro j k
      by_cases h:j=0 <;> simp [h,hu,hdu]
  have hI := (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mp hC
  have he (p : E×Y) : e p=Fin.cons p.1 p.2 := by rcases p with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  have hHead : Integrable (fun p : E×Y=>‖changedHeadSlater u (fun k=>du k p.1) p.2‖^2)
      ((volume : Measure E).prod (volume : Measure Y)) := by
    have h := (hp.integrable_comp_emb e.measurableEmbedding).mpr hI
    change Integrable (fun p : E×Y=>‖changedColumnSlater 0 u du (e p)‖^2) _ at h
    simp_rw [he,actual_changedColumn_head_cons] at h
    exact h
  have h := actual_scaled_changed_head_kinetic volume u du hPair hOrth hD m hm hHead
  change ((N+1:ℕ):ℝ)*(∫ p : E×Y,‖c*changedHeadSlater u (fun k=>du k p.1) p.2‖^2
    ∂(volume : Measure E).prod (volume : Measure Y))=_ at h
  have hHeadEq : (∫ x : X,‖c*changedColumnSlater 0 u du x‖^2)=
      ∫ p : E×Y,‖c*changedHeadSlater u (fun k=>du k p.1) p.2‖^2 ∂(volume : Measure E).prod (volume : Measure Y) := by
    have hh := (hp.integral_comp e.measurableEmbedding (fun x=>‖c*changedColumnSlater 0 u du x‖^2)).symm
    change (∫ x : X,‖c*changedColumnSlater 0 u du x‖^2)=
      ∫ p : E×Y,‖c*changedColumnSlater 0 u du (e p)‖^2 ∂_ at hh
    simp_rw [he,actual_changedColumn_head_cons] at hh
    exact hh
  have hperm := actual_permuted_changed_column_energy u du (Equiv.swap (0:Fin (N+1)) i) 0 c
  rw [Equiv.swap_apply_left] at hperm
  change ((N+1:ℕ):ℝ)*(∫ x : X,‖c*changedColumnSlater i u du x‖^2)=_
  rw [←hperm,hHeadEq]
  exact h

#print axioms actual_permuted_changed_column
#print axioms actual_permuted_changed_column_sq
#print axioms actual_permuted_changed_column_energy
#print axioms actual_changedColumn_head_cons
#print axioms actual_physical_normalized_column_kinetic
end LiebFiniteSpinSewing
