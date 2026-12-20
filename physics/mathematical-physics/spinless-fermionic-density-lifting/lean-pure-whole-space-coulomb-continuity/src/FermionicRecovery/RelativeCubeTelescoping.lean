import FermionicRecovery.ActualLocalReflection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod

/-!
# Complete pair reflection written as a volume-exact finite path
The relative box is invariant under every prefix reflection. The cell
energy estimate may therefore charge the individual local coordinate
reflection at its unreflected distribution, with no change of weights
or enlarged region. Care: oddness is used only for the final simultaneous
reflection, not for each step.
-/
open Set MeasureTheory Filter Function
open scoped BigOperators
namespace FermionicRecovery
set_option maxHeartbeats 850000

variable {m : ℕ}
variable {Y : Type*} [MeasurableSpace Y]

def prefixRelativeReflection (k : ℕ) (z : (Fin m → ℝ) × Y) : (Fin m → ℝ) × Y :=
  ((fun j => if j.val < k then -z.1 j else z.1 j),z.2)

def oneRelativeReflection (i : Fin m) (z : (Fin m → ℝ) × Y) : (Fin m → ℝ) × Y :=
  ((fun j => if j = i then -z.1 j else z.1 j),z.2)

def relativeTensorCube (s : ℝ) : Set ((Fin m → ℝ) × Y) :=
  (univ.pi fun _ => Icc (-s) s) ×ˢ univ

theorem relativeTensorCube_measurable (s : ℝ) :
    MeasurableSet (relativeTensorCube (m := m) (Y := Y) s) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).prod MeasurableSet.univ

theorem prefixRelativeReflection_zero (z : (Fin m → ℝ) × Y) :
    prefixRelativeReflection 0 z = z := by
  apply Prod.ext
  · funext j
    simp [prefixRelativeReflection]
  · rfl

theorem prefixRelativeReflection_full (z : (Fin m → ℝ) × Y) :
    prefixRelativeReflection m z = ((fun j => -z.1 j),z.2) := by
  apply Prod.ext
  · funext j
    simp [prefixRelativeReflection,j.isLt]
  · rfl

theorem prefixRelativeReflection_step (k : ℕ) (hk : k < m) (z : (Fin m → ℝ) × Y) :
    prefixRelativeReflection (k+1) z =
      oneRelativeReflection ⟨k,hk⟩ (prefixRelativeReflection k z) := by
  apply Prod.ext
  · funext j
    change (if j.val < k+1 then -z.1 j else z.1 j) =
      if j = (⟨k,hk⟩ : Fin m) then -(if j.val < k then -z.1 j else z.1 j)
      else (if j.val < k then -z.1 j else z.1 j)
    by_cases he : j = (⟨k,hk⟩ : Fin m)
    · subst j
      simp
    · have hne : j.val ≠ k := by
        intro h
        exact he (Fin.ext h)
      have hlt : j.val < k+1 ↔ j.val < k := by omega
      by_cases h : j.val < k
      · simp only [if_neg he,if_pos h,if_pos (hlt.mpr h)]
      · simp only [if_neg he,if_neg h,if_neg (fun hh => h (hlt.mp hh))]
  · rfl

theorem prefix_relative_cube_invariant (k : ℕ) (s : ℝ) :
    prefixRelativeReflection k ⁻¹' relativeTensorCube (m := m) (Y := Y) s =
      relativeTensorCube s := by
  ext z
  simp only [relativeTensorCube,mem_preimage,mem_prod,mem_univ,and_true,mem_univ_pi,forall_true_left]
  apply forall_congr'
  intro j
  simp only [prefixRelativeReflection,forall_true_left]
  by_cases h : j.val < k
  · simp only [if_pos h,mem_Icc]
    constructor <;> intro hz <;> constructor <;> linarith only [hz.1,hz.2]
  · rw [if_neg h]

theorem prefixRelativeReflection_preserving (k : ℕ) (ν : Measure Y) [SigmaFinite ν] :
    MeasurePreserving (prefixRelativeReflection (m := m) k)
      ((volume : Measure (Fin m → ℝ)).prod ν) ((volume : Measure (Fin m → ℝ)).prod ν) := by
  let f (j : Fin m) (t : ℝ) := if j.val < k then -t else t
  have hf (j : Fin m) :
      MeasurePreserving (f j) (volume : Measure ℝ) volume := by
    by_cases h : j.val < k
    · simpa only [f,if_pos h] using actual_real_volume_reflect
    · simpa only [f,if_neg h] using MeasurePreserving.id (volume : Measure ℝ)
  exact (volume_preserving_pi hf).prod (MeasurePreserving.id ν)

theorem prefixRelativeReflection_preserves_restricted_cube
    (k : ℕ) (s : ℝ) (ν : Measure Y) [SigmaFinite ν] :
    MeasurePreserving (prefixRelativeReflection (m := m) k)
      (((volume : Measure (Fin m → ℝ)).prod ν).restrict (relativeTensorCube s))
      (((volume : Measure (Fin m → ℝ)).prod ν).restrict (relativeTensorCube s)) := by
  have hR := (prefixRelativeReflection_preserving (m := m) k ν).restrict_preimage
    (relativeTensorCube_measurable (m := m) (Y := Y) s)
  rwa [prefix_relative_cube_invariant] at hR

/-- Deterministic telescope used pointwise on true configuration amplitudes. -/
theorem full_reflection_sq_le_sum_path_sq
    (u : (Fin m → ℝ) × Y → ℝ) (z : (Fin m → ℝ) × Y) :
    (u ((fun j => -z.1 j),z.2)-u z)^2 ≤
      (m:ℝ) * ∑ k ∈ Finset.range m,
        (u (prefixRelativeReflection (k+1) z)-u (prefixRelativeReflection k z))^2 := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1 : ℝ))
    (fun k => u (prefixRelativeReflection (k+1) z)-u (prefixRelativeReflection k z))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hCS
  let f (k : ℕ) := u (prefixRelativeReflection k z)
  have hSum (n : ℕ) : (∑ k ∈ Finset.range n, (f (k+1)-f k)) = f n-f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      ring
  change (∑ k ∈ Finset.range m, (f (k+1)-f k))^2 ≤
    (m:ℝ)*∑ k ∈ Finset.range m, (f (k+1)-f k)^2 at hCS
  rw [hSum] at hCS
  simp only [f,prefixRelativeReflection_zero,prefixRelativeReflection_full] at hCS
  exact hCS

end FermionicRecovery
