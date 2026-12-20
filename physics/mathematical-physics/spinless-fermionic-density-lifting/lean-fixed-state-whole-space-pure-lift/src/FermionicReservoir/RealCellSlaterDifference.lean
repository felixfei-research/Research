import FermionicReservoir.RealCellSlater
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import FermionicReservoir.TrigLipschitzBridge

/-!
# The literal real cell Slater translation, without a phase or norm assumption

A finite product telescoping bound is applied to the actual sine Vandermonde
in realCDFSlater. The resulting single-particle difference separates the
difference of the actual localized amplitudes from the shift of their
actual CDF. The unchanged particles appear only through their product of
amplitudes; this is the feature which makes the integrated kinetic bound
recover a mass instead of its inverse. No kinetic conclusion is yet claimed.
-/

open MeasureTheory Set
open scoped BigOperators

namespace FermionicReservoir

set_option maxHeartbeats 600000

private theorem abs_finset_prod_le_pow {κ : Type*} (s : Finset κ) (f : κ → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ i ∈ s, |f i| ≤ M) :
    |∏ i ∈ s, f i| ≤ M ^ s.card := by
  rw [Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) hf

private theorem abs_finset_prod_sub_le {κ : Type*} (s : Finset κ) (f g : κ → ℝ)
    (M η : ℝ) (hM : 1 ≤ M) (hη : 0 ≤ η)
    (hf : ∀ i ∈ s, |f i| ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M)
    (hd : ∀ i ∈ s, |f i - g i| ≤ η) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * M ^ s.card * η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi IH =>
      let F := ∏ j ∈ s, f j
      let G := ∏ j ∈ s, g j
      have hms : 0 ≤ M := zero_le_one.trans hM
      have hF : |F-G| ≤ (s.card : ℝ) * M ^ s.card * η :=
        IH (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hg j (Finset.mem_insert_of_mem hj))
          (fun j hj => hd j (Finset.mem_insert_of_mem hj))
      have hG : |G| ≤ M ^ s.card :=
        abs_finset_prod_le_pow s g M hms (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        Nat.cast_succ, pow_succ]
      change |f i * F - g i * G| ≤ ((s.card : ℝ) + 1) * (M^s.card * M) * η
      rw [show f i * F - g i * G = f i * (F-G) + (f i-g i) * G by ring]
      calc
        _ ≤ |f i| * |F-G| + |f i-g i| * |G| := by
          simpa only [abs_mul] using (abs_add_le (f i * (F-G)) ((f i-g i) * G))
        _ ≤ M * ((s.card : ℝ) * M ^ s.card * η) + η * M ^ s.card := by
          exact add_le_add
            (mul_le_mul (hf i (Finset.mem_insert_self i s)) hF (abs_nonneg _) hms)
            (mul_le_mul (hd i (Finset.mem_insert_self i s)) hG (abs_nonneg _) hη)
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hM
            (show 0 ≤ η * M ^ s.card from mul_nonneg hη (pow_nonneg hms _))
          nlinarith

private def sinePairSet (N : ℕ) : Finset (Sigma fun _ : Fin N => Fin N) :=
  (Finset.univ : Finset (Fin N)).sigma (fun i => Finset.Ioi i)

noncomputable def actualSineProduct {N : ℕ} (t : Fin N → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (2 * Real.sin (Real.pi * (t j-t i)))

noncomputable def actualSineBound (N : ℕ) : ℝ := 2 ^ (sinePairSet N).card

noncomputable def actualSineLipschitz (N : ℕ) : ℝ :=
  (sinePairSet N).card * actualSineBound N * (4*Real.pi)

private theorem actualSineProduct_flatten {N : ℕ} (t : Fin N → ℝ) :
    actualSineProduct t =
      ∏ ij ∈ sinePairSet N, 2 * Real.sin (Real.pi * (t ij.2 - t ij.1)) :=
  Finset.prod_sigma' _ _ _

theorem actualSineProduct_abs_le {N : ℕ} (t : Fin N → ℝ) :
    |actualSineProduct t| ≤ actualSineBound N := by
  rw [actualSineProduct_flatten, actualSineBound]
  apply abs_finset_prod_le_pow _ _ _ (by norm_num)
  intro ij hij
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num)).trans_eq (mul_one _)

theorem actualSineProduct_abs_sub_le {N : ℕ} (t v : Fin N → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hDiff : ∀ i, |t i - v i| ≤ D) :
    |actualSineProduct t - actualSineProduct v| ≤ actualSineLipschitz N * D := by
  simp_rw [actualSineProduct_flatten]
  have hF (w : Fin N → ℝ) (ij : Sigma fun _ : Fin N => Fin N)
      (_ : ij ∈ sinePairSet N) : |2 * Real.sin (Real.pi*(w ij.2-w ij.1))| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num)).trans_eq (mul_one _)
  have hdiff (ij : Sigma fun _ : Fin N => Fin N) (_ : ij ∈ sinePairSet N) :
      |2 * Real.sin (Real.pi*(t ij.2-t ij.1)) - 2 * Real.sin (Real.pi*(v ij.2-v ij.1))| ≤
        4*Real.pi*D := by
    let A := Real.pi * (t ij.2-t ij.1)
    let B := Real.pi * (v ij.2-v ij.1)
    change |2*Real.sin A - 2*Real.sin B| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    have hc : A-B = Real.pi * ((t ij.2 - v ij.2) + -(t ij.1-v ij.1)) := by dsimp [A,B]; ring
    have hd : |A-B| ≤ Real.pi*(D+D) := by
      rw [hc, abs_mul, abs_of_nonneg Real.pi_pos.le]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (by rw [abs_neg]; exact add_le_add (hDiff ij.2) (hDiff ij.1))) Real.pi_pos.le
    have hs := mul_le_mul_of_nonneg_left ((realSin_abs_sub_le A B).trans hd) (by norm_num : 0 ≤ (2:ℝ))
    convert hs using 1 <;> ring
  have H := abs_finset_prod_sub_le (sinePairSet N) _ _ 2 (4*Real.pi*D)
    (by norm_num) (by positivity) (hF t) (hF v) hdiff
  exact H.trans_eq (by unfold actualSineLipschitz actualSineBound; ring)

section Actual

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]

/-- Exact one-particle difference of the original real Slater. The other particles
factor out through their amplitudes; the remaining phase is the actual CDF. -/
theorem realCDFSlater_first_abs_diff {n : ℕ} (b : ℝ × Y → ℝ) (z z' : ℝ × Y)
    (y : Fin n → ℝ × Y) :
    |realCDFSlater (ν := ν) b (Fin.cons z' y) - realCDFSlater (ν := ν) b (Fin.cons z y)| ≤
      |(Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹ * ∏ j, b (y j)| *
      (actualSineBound (n+1) * |b z' - b z| +
        |b z| * actualSineLipschitz (n+1) *
          |cumulative (axisMarginal (ν := ν) b) z'.1 -
            cumulative (axisMarginal (ν := ν) b) z.1|) := by
  let F := cumulative (axisMarginal (ν := ν) b)
  let t (w : ℝ × Y) (i : Fin (n+1)) := F ((Fin.cons w y : Fin (n+1) → ℝ × Y) i).1
  let R : ℝ := (Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹ * ∏ j, b (y j)
  let D := |F z'.1 - F z.1|
  have hState (w : ℝ × Y) :
      realCDFSlater (ν := ν) b (Fin.cons w y) = R * (b w * actualSineProduct (t w)) := by
    unfold realCDFSlater R actualSineProduct
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change (Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹ * (b w * ∏ j, b (y j)) *
      (∏ i, ∏ j ∈ Finset.Ioi i, (2*Real.sin (Real.pi*(t w j-t w i)))) = _
    ring
  have hD (i : Fin (n+1)) : |t z' i - t z i| ≤ D := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [t, D, abs_nonneg]
  have hPhase := actualSineProduct_abs_sub_le (t z') (t z) D (abs_nonneg _) hD
  have hV := actualSineProduct_abs_le (t z')
  rw [hState z', hState z, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg R)
  rw [show b z' * actualSineProduct (t z') - b z * actualSineProduct (t z) =
    (b z'-b z) * actualSineProduct (t z') +
      b z * (actualSineProduct (t z')-actualSineProduct (t z)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hA := mul_le_mul_of_nonneg_left hV (abs_nonneg (b z' - b z))
  have hB := mul_le_mul_of_nonneg_left hPhase (abs_nonneg (b z))
  have h := add_le_add hA hB
  convert h using 1 <;> dsimp [D,F] <;> ring

end Actual

end FermionicReservoir
