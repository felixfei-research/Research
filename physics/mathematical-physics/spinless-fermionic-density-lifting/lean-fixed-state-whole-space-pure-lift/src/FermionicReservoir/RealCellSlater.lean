import FermionicReservoir.CDFOrbitals
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Complex.BigOperators

/-!
# Real pointwise choice of the actual centered CDF Slater

Projective Vandermonde with (exp(iπP), exp(-iπP)) makes all half-integer
centering exact without counting pair phases. After stripping a single
unit-modulus phase depending only on N, this is a real-valued Slater.
The pointwise ordering sign will be common to *all* cell CDFs; it uses
only the first coordinates, not the cell, no sorting permutation or
assumed sign. The Sobolev gluing theorem remains separate.
-/

open scoped BigOperators Matrix
open Set Filter MeasureTheory

namespace FermionicReservoir

private noncomputable def halfExpArg (t : ℝ) : ℂ :=
  ((Real.pi * t : ℝ) : ℂ) * Complex.I

private noncomputable def wavePlus (t : ℝ) : ℂ :=
  Complex.exp (halfExpArg t)

private noncomputable def waveMinus (t : ℝ) : ℂ :=
  Complex.exp (-halfExpArg t)

private theorem projectiveWaves_center {n : ℕ} (j : Fin (n+1)) (t : ℝ) :
    wavePlus t ^ j.val * waveMinus t ^ j.rev.val =
    phase ((j.val : ℝ) - (((n+1 : ℕ) : ℝ) - 1)/2) t := by
  unfold wavePlus waveMinus halfExpArg phase
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  apply congrArg Complex.exp
  have he : (j.rev.val : ℂ) + (j.val : ℂ) = (n : ℂ) := by
    exact_mod_cast Fin.rev_add_cast j
  push_cast
  linear_combination -(↑Real.pi * ↑t * Complex.I) * he

private theorem projectiveWaves_pair (t u : ℝ) :
    wavePlus u * waveMinus t - wavePlus t * waveMinus u =
    Complex.I * ((2 * Real.sin (Real.pi * (u-t)) : ℝ) : ℂ) := by
  let z : ℂ := ((Real.pi * (u-t) : ℝ) : ℂ)
  have hu : halfExpArg u + (-halfExpArg t) = z * Complex.I := by
    dsimp [halfExpArg, z]
    push_cast
    ring
  have ht : halfExpArg t + (-halfExpArg u) = -z * Complex.I := by
    dsimp [halfExpArg, z]
    push_cast
    ring
  unfold wavePlus waveMinus
  rw [← Complex.exp_add, ← Complex.exp_add, hu, ht, Complex.ofReal_mul, Complex.ofReal_sin]
  change Complex.exp (z*Complex.I) - Complex.exp (-z*Complex.I) =
    Complex.I * (2 * Complex.sin z)
  rw [Complex.sin]
  calc
    _ = -(Complex.exp (-z*Complex.I) - Complex.exp (z*Complex.I)) := by ring
    _ = (Complex.I * Complex.I) *
          (Complex.exp (-z*Complex.I) - Complex.exp (z*Complex.I)) := by
      rw [Complex.I_mul_I, neg_one_mul]
    _ = _ := by ring

private noncomputable def pairUnit (N : ℕ) : ℂ :=
  ∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, Complex.I

private theorem pairUnit_norm (N : ℕ) : ‖pairUnit N‖ = 1 := by
  simp only [pairUnit, Complex.norm_prod, Complex.norm_I, Finset.prod_const_one]

section Cell

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]

private noncomputable def cellCDF (b : ℝ × Y → ℝ) : ℝ → ℝ :=
  cumulative (axisMarginal (ν := ν) b)

noncomputable def realCDFSlater {n : ℕ} (b : ℝ × Y → ℝ)
    (x : Fin (n+1) → ℝ × Y) : ℝ :=
  (Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹ * (∏ i, b (x i)) *
    ∏ i, ∏ j ∈ Finset.Ioi i,
      (2 * Real.sin (Real.pi * (cellCDF (ν := ν) b (x j).1 - cellCDF (ν := ν) b (x i).1)))

private theorem normalizedSlater_eq_pairUnit_mul_real {n : ℕ} (b : ℝ × Y → ℝ)
    (x : Fin (n+1) → ℝ × Y) :
    normalizedSlater (harrimanCell (ν := ν) b) x =
      pairUnit (n+1) * (realCDFSlater (ν := ν) b x : ℂ) := by
  let t : Fin (n+1) → ℝ := fun i => cellCDF (ν := ν) b (x i).1
  let v : Fin (n+1) → ℂ := fun i => wavePlus (t i)
  let w : Fin (n+1) → ℂ := fun i => waveMinus (t i)
  have hA : orbitalMatrix (harrimanCell (ν := ν) b) x =
      Matrix.of (fun i j => (b (x j) : ℂ) * (Matrix.projVandermonde v w)ᵀ i j) := by
    ext i j
    change (b (x j) : ℂ) * phase ((i.val : ℝ) - (((n+1 : ℕ) : ℝ) - 1)/2) (t j) =
      (b (x j) : ℂ) * (v j ^ i.val * w j ^ i.rev.val)
    exact congrArg (fun c : ℂ => (b (x j) : ℂ) * c)
      (projectiveWaves_center i (t j)).symm
  unfold normalizedSlater slaterDet
  rw [hA, Matrix.det_mul_row, Matrix.det_transpose, Matrix.det_projVandermonde]
  have hprod : (∏ i, ∏ j ∈ Finset.Ioi i, (v j * w i - v i * w j)) =
      pairUnit (n+1) *
      ((∏ i, ∏ j ∈ Finset.Ioi i, (2 * Real.sin (Real.pi * (t j - t i)))) : ℝ) := by
    calc
      _ = ∏ i : Fin (n+1), ∏ j ∈ Finset.Ioi i,
          (Complex.I * ((2 * Real.sin (Real.pi * (t j - t i)) : ℝ) : ℂ)) := by
        simp only [v, w, projectiveWaves_pair]
      _ = (∏ i : Fin (n+1), ∏ _j ∈ Finset.Ioi i, Complex.I) *
          ∏ i : Fin (n+1), ∏ j ∈ Finset.Ioi i, ((2 * Real.sin (Real.pi * (t j - t i)) : ℝ) : ℂ) := by
        simp_rw [Finset.prod_mul_distrib]
      _ = _ := by simp only [pairUnit, Complex.ofReal_prod]
  rw [hprod]
  unfold realCDFSlater
  simp only [Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_inv]
  dsimp only [t]
  ring

theorem normSq_normalizedSlater_eq_realCDFSlater_sq {n : ℕ} (b : ℝ × Y → ℝ)
    (x : Fin (n+1) → ℝ × Y) :
    Complex.normSq (normalizedSlater (harrimanCell (ν := ν) b) x) =
    (realCDFSlater (ν := ν) b x)^2 := by
  rw [normalizedSlater_eq_pairUnit_mul_real, Complex.normSq_eq_norm_sq, norm_mul,
    pairUnit_norm, one_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem realCDFSlater_permute {n : ℕ} (b : ℝ × Y → ℝ) (x : Fin (n+1) → ℝ × Y)
    (σ : Equiv.Perm (Fin (n+1))) :
    realCDFSlater (ν := ν) b (x ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * realCDFSlater (ν := ν) b x := by
  have h := normalizedSlater_permute (harrimanCell (ν := ν) b) x σ
  simp only [normalizedSlater_eq_pairUnit_mul_real] at h
  have hunit : pairUnit (n+1) ≠ 0 := by
    intro hzero
    have hn := pairUnit_norm (n+1)
    rw [hzero, norm_zero] at hn
    norm_num at hn
  have h' := mul_left_cancel₀ hunit
    (show pairUnit (n+1) * (realCDFSlater (ν := ν) b (x ∘ σ) : ℂ) =
      pairUnit (n+1) * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (realCDFSlater (ν := ν) b x : ℂ)) by
      rw [h]
      ring)
  exact_mod_cast h'

theorem realCDFSlater_zero_of_amplitude_zero {n : ℕ} (b : ℝ × Y → ℝ)
    {x : Fin (n+1) → ℝ × Y} {i : Fin (n+1)} (hi : b (x i) = 0) :
    realCDFSlater (ν := ν) b x = 0 := by
  unfold realCDFSlater
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_mul]

/-- The real state inherits the exact particle marginal of the compiled CDF Slater. -/
theorem realCDFSlater_density {n : ℕ} (b : ℝ × Y → ℝ)
    (hb : Measurable b) (hI : Integrable (fun z => b z ^ 2) (volume.prod ν))
    (hNorm : (∫ z, b z ^ 2 ∂(volume.prod ν)) = 1)
    {g : ℝ → ℝ} (hgC : Continuous g)
    (hgAE : axisMarginal (ν := ν) b =ᵐ[volume] g) (z : ℝ × Y) :
    ((n+1 : ℕ) : ℝ) *
      (∫ y : Fin n → ℝ × Y, (realCDFSlater (ν := ν) b (Fin.cons z y))^2
         ∂(Measure.pi fun _ : Fin n => volume.prod ν)) = ((n+1 : ℕ) : ℝ) * b z ^ 2 := by
  simpa only [normSq_normalizedSlater_eq_realCDFSlater_sq] using
    (harrimanCell_slater_density (ν := ν) (n := n) b hb hI hNorm hgC hgAE z)

private theorem cellCDF_mono_bounded (b : ℝ × Y → ℝ)
    (hI : Integrable (fun z => b z ^ 2) (volume.prod ν))
    (hNorm : (∫ z, b z ^ 2 ∂(volume.prod ν)) = 1) :
    Monotone (cellCDF (ν := ν) b) ∧
      (∀ t, 0 ≤ cellCDF (ν := ν) b t ∧ cellCDF (ν := ν) b t ≤ 1) := by
  have hRawI : Integrable (axisMarginal (ν := ν) b) volume := hI.integral_prod_left
  have hpos (t : ℝ) : 0 ≤ axisMarginal (ν := ν) b t :=
    integral_nonneg (fun y => sq_nonneg (b (t,y)))
  have hmass : (∫ t, axisMarginal (ν := ν) b t) = 1 :=
    (integral_prod _ hI).symm.trans hNorm
  unfold cellCDF cumulative
  constructor
  · intro a c hac
    exact setIntegral_mono_set hRawI.integrableOn (Eventually.of_forall hpos)
      (ae_of_all _ (Set.Iic_subset_Iic.mpr hac))
  · intro t
    refine ⟨integral_nonneg hpos, ?_⟩
    rw [← hmass]
    exact setIntegral_le_integral hRawI (Eventually.of_forall hpos)

/-- Only first-coordinate order matters. Same orientation for every nonnegative cell amplitude. -/
noncomputable def axisOrderSign {N : ℕ} (T : Fin N → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, if T i ≤ T j then 1 else -1

theorem axisOrderSign_sq {N : ℕ} (T : Fin N → ℝ) : axisOrderSign T ^ 2 = 1 := by
  simp_rw [axisOrderSign, ← Finset.prod_pow]
  have h (i j : Fin N) : (if T i ≤ T j then (1 : ℝ) else -1)^2 = 1 := by
    split_ifs <;> norm_num
  simp only [h, Finset.prod_const_one]

theorem realCDFSlater_common_orientation {n : ℕ} (b : ℝ × Y → ℝ)
    (x : Fin (n+1) → ℝ × Y) (hb : ∀ i, 0 ≤ b (x i))
    (hI : Integrable (fun z => b z ^ 2) (volume.prod ν))
    (hNorm : (∫ z, b z ^ 2 ∂(volume.prod ν)) = 1) :
    0 ≤ axisOrderSign (fun i => (x i).1) * realCDFSlater (ν := ν) b x := by
  let P := cellCDF (ν := ν) b
  obtain ⟨hP, hPb⟩ := cellCDF_mono_bounded b hI hNorm
  have hpair (i j : Fin (n+1)) :
      0 ≤ (if (x i).1 ≤ (x j).1 then (1 : ℝ) else -1) *
        (2 * Real.sin (Real.pi * (P (x j).1 - P (x i).1))) := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hlo : -1 ≤ P (x j).1 - P (x i).1 := by
      linarith [(hPb (x j).1).1, (hPb (x i).1).2]
    have hhi : P (x j).1 - P (x i).1 ≤ 1 := by
      linarith [(hPb (x j).1).2, (hPb (x i).1).1]
    split_ifs with hj
    · rw [one_mul]
      apply mul_nonneg (by norm_num)
      refine Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hpi (sub_nonneg.mpr (hP hj))) ?_
      simpa using mul_le_mul_of_nonneg_left hhi hpi
    · apply mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      refine Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (mul_nonpos_of_nonneg_of_nonpos hpi (sub_nonpos.mpr (hP (le_of_not_ge hj)))) ?_
      simpa using mul_le_mul_of_nonneg_left hlo hpi
  let a : ℝ := (Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹ * (∏ i, b (x i))
  let signs : ℝ := axisOrderSign (fun i => (x i).1)
  let waves : ℝ := ∏ i : Fin (n+1), ∏ j ∈ Finset.Ioi i,
    (2 * Real.sin (Real.pi * (P (x j).1 - P (x i).1)))
  have ha : 0 ≤ a :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hb i)
  have hw : 0 ≤ signs * waves := by
    dsimp only [signs, waves, axisOrderSign]
    simp_rw [← Finset.prod_mul_distrib]
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => hpair i j
  change 0 ≤ signs * (a * waves)
  rw [show signs * (a * waves) = a * (signs * waves) by ring]
  exact mul_nonneg ha hw

end Cell
end FermionicReservoir
