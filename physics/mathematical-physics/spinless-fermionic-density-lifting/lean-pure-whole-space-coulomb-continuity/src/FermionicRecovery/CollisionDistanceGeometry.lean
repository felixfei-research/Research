import FermionicCompactness.ConfigurationCartesianChart
import FermionicReservoir.GridPartition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Exact common-collision distance: smooth square, exchange symmetry, Lipschitz root
The collision distance is the norm of an explicit finite Euclidean vector.
The square is smooth even at the full diagonal. The norm comparison
therefore estimates actual cutoff derivatives after a smooth function of
the squared distance, without applying a derivative formula at D=0.
-/
open Set MeasureTheory Filter Function
open scoped BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 950000

variable {d N : ℕ}

noncomputable def collisionLengthVector (X : Fin N → PhysicalPoint d) :
    EuclideanSpace ℝ (Fin N × Fin N) :=
  (EuclideanSpace.measurableEquiv (Fin N × Fin N)).symm
    (fun p => if p.1 < p.2 then ‖X p.1-X p.2‖ else 0)

theorem collisionLengthVector_norm_sq (X : Fin N → PhysicalPoint d) :
    ‖collisionLengthVector X‖^2 = collisionSq X := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  unfold collisionSq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ‖if i<j then ‖X i-X j‖ else (0:ℝ)‖^2 = _
  by_cases hij : i<j <;> simp [hij,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem collisionDistance_eq_collisionLengthVector_norm (X : Fin N → PhysicalPoint d) :
    collisionDistance X = ‖collisionLengthVector X‖ := by
  unfold collisionDistance
  rw [← collisionLengthVector_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem actual_collisionDistance_lipschitz (X Y : Fin N → PhysicalPoint d) :
    |collisionDistance X-collisionDistance Y| ≤ (2*(N:ℝ))*‖X-Y‖ := by
  let A := collisionLengthVector X
  let B := collisionLengthVector Y
  let T := 2*‖X-Y‖
  have hT : 0 ≤ T := mul_nonneg (by norm_num) (norm_nonneg _)
  have hEach (i j : Fin N) : ‖(A-B) (i,j)‖ ≤ T := by
    change |(if i<j then ‖X i-X j‖ else (0:ℝ))-(if i<j then ‖Y i-Y j‖ else 0)| ≤ T
    by_cases hij : i<j
    · simp only [if_pos hij]
      have h0 := abs_norm_sub_norm_le (X i-X j) (Y i-Y j)
      have hEq : (X i-X j)-(Y i-Y j) = (X i-Y i)-(X j-Y j) := by abel
      rw [hEq] at h0
      have hi : ‖X i-Y i‖ ≤ ‖X-Y‖ := norm_le_pi_norm (X-Y) i
      have hj : ‖X j-Y j‖ ≤ ‖X-Y‖ := norm_le_pi_norm (X-Y) j
      exact h0.trans ((norm_sub_le _ _).trans ((add_le_add hi hj).trans_eq (by unfold T; ring)))
    · simpa only [if_neg hij,sub_self,abs_zero] using hT
  have hSq : ‖A-B‖^2 ≤ ((N:ℝ)*T)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, T^2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          (sq_le_sq₀ (norm_nonneg _) hT).mpr (hEach i j)))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hAB := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hT)).mp hSq
  rw [collisionDistance_eq_collisionLengthVector_norm,collisionDistance_eq_collisionLengthVector_norm]
  exact (abs_norm_sub_norm_le A B).trans (hAB.trans_eq (by unfold T; ring))

theorem actual_collisionSq_contDiff :
    ContDiff ℝ ∞ (fun X : Fin N → PhysicalPoint d => collisionSq X) := by
  unfold collisionSq
  refine ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => ?_))
  by_cases hij : i<j
  · simp only [if_pos hij]
    have hEq (X : Fin N → PhysicalPoint d) :
        ‖X i-X j‖^2 = ∑ k : Fin (d+1), (X i k-X j k)^2 := by
      simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
    simp_rw [hEq]
    refine ContDiff.sum (fun k _ => ?_)
    have hi : ContDiff ℝ ∞ (fun X : Fin N → PhysicalPoint d => X i k) :=
      (EuclideanSpace.proj k).contDiff.comp (contDiff_apply ℝ (PhysicalPoint d) i)
    have hj : ContDiff ℝ ∞ (fun X : Fin N → PhysicalPoint d => X j k) :=
      (EuclideanSpace.proj k).contDiff.comp (contDiff_apply ℝ (PhysicalPoint d) j)
    exact (hi.sub hj).pow 2
  · simpa only [if_neg hij] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin N → PhysicalPoint d => (0:ℝ)))

private theorem collisionSq_twice_eq_all_pairs (X : Fin N → PhysicalPoint d) :
    2*collisionSq X = ∑ i : Fin N, ∑ j : Fin N, ‖X i-X j‖^2 := by
  let f (i j : Fin N) : ℝ := if i<j then ‖X i-X j‖^2 else 0
  have hFlip : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  calc
    _ = (∑ i, ∑ j, f i j)+(∑ i, ∑ j, f j i) := by
      rw [hFlip]
      change 2*(∑ i, ∑ j, f i j) = (∑ i, ∑ j, f i j)+(∑ i, ∑ j, f i j)
      ring
    _ = ∑ i, ∑ j, (f i j+f j i) := by simp only [Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hij | he | hji
      · simp [f,hij,not_lt_of_ge hij.le]
      · subst j
        simp [f]
      · simp only [f,if_pos hji,if_neg (not_lt_of_ge hji.le),zero_add]
        rw [norm_sub_rev]

theorem actual_collisionSq_permutation (X : Fin N → PhysicalPoint d)
    (σ : Equiv.Perm (Fin N)) : collisionSq (X ∘ σ) = collisionSq X := by
  have hReindex : (∑ i : Fin N, ∑ j : Fin N, ‖X (σ i)-X (σ j)‖^2) =
      ∑ i : Fin N, ∑ j : Fin N, ‖X i-X j‖^2 := by
    calc
      _ = ∑ i : Fin N, ∑ j : Fin N, ‖X (σ i)-X j‖^2 :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => ‖X (σ i)-X j‖^2)
      _ = _ := Equiv.sum_comp σ (fun i => ∑ j : Fin N, ‖X i-X j‖^2)
  have hL := collisionSq_twice_eq_all_pairs (X ∘ σ)
  have hR := collisionSq_twice_eq_all_pairs X
  simp only [Function.comp_apply] at hL
  rw [hReindex] at hL
  linarith only [hL,hR]

end FermionicRecovery
