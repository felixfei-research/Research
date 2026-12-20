import FermionicReservoir.SlaterMarginal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# CDF orbital interface for the actual Slater marginal

Uncompiled authoring source on f897ebcf provider interfaces. The only
one-dimensional regularity input is a continuous representative of the first-axis
marginal, not pointwise continuity of an arbitrary raw marginal. The weak H¹
slice-norm theorem remains to be formalized; no Gram or density identity is assumed.
-/

open scoped BigOperators ComplexConjugate
open Set Filter MeasureTheory
open Topology

namespace FermionicReservoir

noncomputable def cumulative (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Iic t, g s

/-- Changing a slice marginal on a Lebesgue-null set changes no cumulative value. -/
theorem cumulative_congr_ae {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) :
    cumulative g₁ = cumulative g₂ := by
  funext t
  exact integral_congr_ae (ae_restrict_of_ae h)

private theorem cumulative_hasDerivAt {g : ℝ → ℝ} (hgC : Continuous g)
    (hgI : Integrable g volume) (t : ℝ) :
    HasDerivAt (cumulative g) (g t) t := by
  have hprim : cumulative g = fun x => (∫ s in (0 : ℝ)..x, g s) + cumulative g 0 := by
    funext x
    have hx := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x)
      (f := g) (μ := volume) hgI.integrableOn hgI.integrableOn
    exact sub_eq_iff_eq_add.mp hx
  rw [hprim]
  exact (intervalIntegral.integral_hasDerivAt_right
    (a := 0) (b := t) hgI.intervalIntegrable
    hgC.aestronglyMeasurable.stronglyMeasurableAtFilter hgC.continuousAt).add_const _

private theorem cumulative_continuous {g : ℝ → ℝ} (hgC : Continuous g)
    (hgI : Integrable g volume) : Continuous (cumulative g) :=
  continuous_iff_continuousAt.mpr (fun t => (cumulative_hasDerivAt hgC hgI t).continuousAt)

private theorem cumulative_neg_nat_limit {g : ℝ → ℝ} (hgI : Integrable g volume) :
    Tendsto (fun n : ℕ => cumulative g (-(n : ℝ))) atTop (𝓝 0) := by
  have hsets : Antitone (fun n : ℕ => Iic (-(n : ℝ))) := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    change x ≤ -(n : ℝ) at hx
    change x ≤ -(m : ℝ)
    exact hx.trans (neg_le_neg hmn')
  have hzero : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      have hk := hx n
      linarith
    · exact False.elim
  have h := tendsto_setIntegral_of_antitone (f := g) (μ := volume)
    (fun _ => measurableSet_Iic) hsets ⟨0, hgI.integrableOn⟩
  simpa [cumulative, hzero] using h

private theorem cumulative_nat_limit {g : ℝ → ℝ} (hgI : Integrable g volume) :
    Tendsto (fun n : ℕ => cumulative g n) atTop (𝓝 (∫ t, g t)) := by
  have hsets : Monotone (fun n : ℕ => Iic (n : ℝ)) := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    change x ≤ (m : ℝ) at hx
    change x ≤ (n : ℝ)
    exact hx.trans hmn'
  have huniv : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn.le⟩
  have h := tendsto_setIntegral_of_monotone (f := g) (μ := volume)
    (fun _ => measurableSet_Iic) hsets hgI.integrableOn
  simpa [cumulative, huniv] using h

/-- Centered orbitals use real half-integer frequencies; phase differences are integers. -/
noncomputable def phase (k t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I)

private theorem phase_zero_frequency (t : ℝ) : phase 0 t = 1 := by
  simp [phase]

private theorem phase_zero_argument (k : ℝ) : phase k 0 = 1 := by
  simp [phase]

private theorem phase_continuous (k : ℝ) : Continuous (phase k) := by
  unfold phase
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

private theorem conj_phase_mul (k l t : ℝ) :
    conj (phase k t) * phase l t = phase (l-k) t := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem phase_normSq (k t : ℝ) : Complex.normSq (phase k t) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, conj_phase_mul]
  simp [phase]

private theorem norm_phase (k t : ℝ) : ‖phase k t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [Complex.normSq_eq_norm_sq] using phase_normSq k t

private noncomputable def frequencyCoeff (k : ℤ) : ℂ :=
  (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

private theorem phase_integer (k : ℤ) (t : ℝ) :
    phase (k : ℝ) t = Complex.exp (frequencyCoeff k * (t : ℂ)) := by
  unfold phase frequencyCoeff
  congr 1
  push_cast
  ring

private theorem phase_integer_one (k : ℤ) : phase (k : ℝ) 1 = 1 := by
  rw [phase_integer]
  simpa [frequencyCoeff] using Complex.exp_int_mul_two_pi_mul_I k

private theorem integral_local_complex_exp {c : ℂ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Complex.exp (c * (t : ℂ))) =
      (Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))) / c := by
  have hprim (t : ℝ) :
      HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
    rw [← mul_div_cancel_right₀ (Complex.exp (c * (t : ℂ))) hc]
    apply ((Complex.hasDerivAt_exp _).comp t _).div_const c
    simpa only [mul_one] using ((hasDerivAt_id (t : ℂ)).const_mul c).comp_ofReal
  have hcont : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  calc
    _ = Complex.exp (c * (b : ℂ)) / c - Complex.exp (c * (a : ℂ)) / c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprim t)
        (hcont.intervalIntegrable a b)
    _ = _ := (sub_div _ _ _).symm

/-- The distributional-coordinate change for an actual cumulative distribution,
specialized to its Fourier characters. It makes no strict-monotonicity assumption. -/
theorem interval_cumulative_phase {g : ℝ → ℝ} (hgC : Continuous g)
    (hgI : Integrable g volume) (k : ℤ) (a b : ℝ) :
    (∫ t in a..b, (g t : ℂ) * phase (k : ℝ) (cumulative g t)) =
      ∫ u in cumulative g a..cumulative g b, phase (k : ℝ) u := by
  simpa [Function.comp_def, Complex.real_smul] using
    (intervalIntegral.integral_comp_smul_deriv
      (f := cumulative g) (f' := g) (g := phase (k : ℝ))
      (a := a) (b := b) (fun t _ => cumulative_hasDerivAt hgC hgI t)
      hgC.continuousOn (phase_continuous _))

theorem integral_cumulative_character {g : ℝ → ℝ} (hgC : Continuous g)
    (hgI : Integrable g volume) (hmass : (∫ t, g t) = 1) (k : ℤ) :
    (∫ t, (g t : ℂ) * phase (k : ℝ) (cumulative g t)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [Int.cast_zero, phase_zero_frequency, mul_one, if_true]
    rw [integral_complex_ofReal, hmass] <;> norm_num
  · rw [if_neg hk]
    let f : ℝ → ℂ := fun t => (g t : ℂ) * phase (k : ℝ) (cumulative g t)
    have hfC : Continuous f :=
      (Complex.continuous_ofReal.comp hgC).mul
        ((phase_continuous _).comp (cumulative_continuous hgC hgI))
    have hfI : Integrable f volume := by
      refine hgI.norm.mono' hfC.aestronglyMeasurable (ae_of_all _ (fun t => ?_))
      simp [f, norm_mul, norm_phase, Complex.norm_real]
    have hsets : Monotone (fun n : ℕ => Ioc (-(n : ℝ)) n) := by
      intro m n hmn x hx
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact ⟨(neg_le_neg hmn').trans_lt hx.1, hx.2.trans hmn'⟩
    have huniv : (⋃ n : ℕ, Ioc (-(n : ℝ)) n) = univ := by
      ext t
      simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (max t (-t))
      exact ⟨n, by linarith [le_max_right t (-t)], by linarith [le_max_left t (-t)]⟩
    have hlimLeft : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..(n : ℝ), f t) atTop
        (𝓝 (∫ t, f t)) := by
      have h := tendsto_setIntegral_of_monotone (f := f) (μ := volume)
        (fun _ => measurableSet_Ioc) hsets hfI.integrableOn
      convert h using 1
      · funext n
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        exact intervalIntegral.integral_of_le (neg_le_self hn0)
      · simp [huniv]
    have hcoeff : frequencyCoeff k ≠ 0 := by
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      exact mul_ne_zero hkC (mul_ne_zero
        (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have hEq (n : ℕ) :
        (∫ t in (-(n : ℝ))..(n : ℝ), f t) =
          (phase (k : ℝ) (cumulative g n) -
            phase (k : ℝ) (cumulative g (-(n : ℝ)))) / frequencyCoeff k := by
      unfold f
      rw [interval_cumulative_phase hgC hgI]
      simp_rw [phase_integer]
      exact integral_local_complex_exp hcoeff _ _
    have hu : Tendsto (fun n : ℕ => phase (k : ℝ) (cumulative g n)) atTop (𝓝 1) := by
      simpa only [hmass, phase_integer_one] using
        ((phase_continuous (k : ℝ)).tendsto (∫ t, g t)).comp (cumulative_nat_limit hgI)
    have hl : Tendsto (fun n : ℕ => phase (k : ℝ) (cumulative g (-(n : ℝ)))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, phase_zero_argument] using
        ((phase_continuous (k : ℝ)).tendsto 0).comp (cumulative_neg_nat_limit hgI)
    have hlimRight : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..(n : ℝ), f t) atTop
        (𝓝 0) := by
      simpa only [hEq, sub_self, zero_div] using (hu.sub hl).div_const (frequencyCoeff k)
    exact tendsto_nhds_unique hlimLeft hlimRight

section Cell

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]

noncomputable def axisMarginal (b : ℝ × Y → ℝ) (t : ℝ) : ℝ :=
  ∫ y, b (t,y)^2 ∂ν

private noncomputable def centeredFrequency {N : ℕ} (j : Fin N) : ℝ :=
  (j.val : ℝ) - ((N : ℝ) - 1) / 2

noncomputable def harrimanCell {N : ℕ} (b : ℝ × Y → ℝ) (j : Fin N)
    (z : ℝ × Y) : ℂ :=
  (b z : ℂ) * phase (centeredFrequency j) (cumulative (axisMarginal (ν := ν) b) z.1)

private theorem cell_pair {N : ℕ} (b : ℝ × Y → ℝ)
    (i j : Fin N) (z : ℝ × Y) :
    conj (harrimanCell (ν := ν) b i z) * harrimanCell (ν := ν) b j z =
      (b z ^ 2 : ℝ) * phase (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ)
        (cumulative (axisMarginal (ν := ν) b) z.1) := by
  let t := cumulative (axisMarginal (ν := ν) b) z.1
  have hfreq : centeredFrequency j - centeredFrequency i =
      (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) := by
    unfold centeredFrequency
    push_cast
    ring
  unfold harrimanCell
  rw [map_mul, Complex.conj_ofReal]
  change ((b z : ℂ) * conj (phase (centeredFrequency i) t)) *
      ((b z : ℂ) * phase (centeredFrequency j) t) = _
  rw [show ((b z : ℂ) * conj (phase (centeredFrequency i) t)) *
      ((b z : ℂ) * phase (centeredFrequency j) t) =
      ((b z : ℂ)^2) *
        (conj (phase (centeredFrequency i) t) * phase (centeredFrequency j) t) by ring]
  rw [conj_phase_mul, hfreq]
  norm_cast

private theorem integrable_cell_pair {N : ℕ} (b : ℝ × Y → ℝ)
    (hb : Measurable b) (hI : Integrable (fun z => b z ^ 2) (volume.prod ν))
    {g : ℝ → ℝ} (hgC : Continuous g)
    (hgAE : axisMarginal (ν := ν) b =ᵐ[volume] g) (i j : Fin N) :
    Integrable (fun z => conj (harrimanCell (ν := ν) b i z) *
      harrimanCell (ν := ν) b j z) (volume.prod ν) := by
  have hgRawI : Integrable (axisMarginal (ν := ν) b) volume := hI.integral_prod_left
  have hgI : Integrable g volume := hgRawI.congr hgAE
  have hP := cumulative_congr_ae hgAE
  have hm : Measurable (fun z : ℝ × Y =>
      phase (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ)
        (cumulative (axisMarginal (ν := ν) b) z.1)) :=
    by rw [hP]
       exact ((phase_continuous _).comp (cumulative_continuous hgC hgI)).measurable.comp measurable_fst
  simp_rw [cell_pair]
  have hm' := (Complex.continuous_ofReal.measurable.comp (hb.pow_const 2)).mul hm
  refine hI.mono' hm'.aestronglyMeasurable (ae_of_all _ (fun z => ?_))
  have hb2 : (0 : ℝ) ≤ b z ^ 2 := sq_nonneg (b z)
  simp [norm_mul, norm_phase, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb2]

/-- Gram identity for the actual CDF orbitals on the cell coordinate product. -/
theorem harrimanCell_gram {N : ℕ} (b : ℝ × Y → ℝ)
    (hb : Measurable b) (hI : Integrable (fun z => b z ^ 2) (volume.prod ν))
    (hNorm : (∫ z, b z ^ 2 ∂(volume.prod ν)) = 1)
    {g : ℝ → ℝ} (hgC : Continuous g)
    (hgAE : axisMarginal (ν := ν) b =ᵐ[volume] g) (i j : Fin N) :
    (∫ z, conj (harrimanCell (ν := ν) b i z) * harrimanCell (ν := ν) b j z
      ∂(volume.prod ν)) = if i = j then 1 else 0 := by
  have hgRawI : Integrable (axisMarginal (ν := ν) b) volume := hI.integral_prod_left
  have hgI : Integrable g volume := hgRawI.congr hgAE
  have hgNorm : (∫ t, g t) = 1 := by
    rw [← integral_congr_ae hgAE]
    change (∫ t, ∫ y, b (t,y)^2 ∂ν) = 1
    exact (integral_prod _ hI).symm.trans hNorm
  rw [integral_prod _ (integrable_cell_pair b hb hI hgC hgAE i j)]
  simp_rw [cell_pair, integral_mul_const, integral_complex_ofReal,
    cumulative_congr_ae hgAE]
  have hweight :
      (fun t => (axisMarginal (ν := ν) b t : ℂ) *
           phase (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) (cumulative g t))
        =ᵐ[volume]
      (fun t => (g t : ℂ) *
           phase (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) (cumulative g t)) := by
        filter_upwards [hgAE] with t ht
        rw [ht]
  change (∫ t, (axisMarginal (ν := ν) b t : ℂ) *
      phase (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) (cumulative g t)) =
        (if i = j then 1 else 0)
  rw [integral_congr_ae hweight]
  have hchar := integral_cumulative_character hgC hgI hgNorm
    ((j.val : ℤ) - (i.val : ℤ))
  have hdelta : (if (j.val : ℤ) - (i.val : ℤ) = 0 then (1 : ℂ) else 0) =
      if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp
    · have hz : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := by
        intro h
        have hval : (j.val : ℤ) = (i.val : ℤ) := sub_eq_zero.mp h
        exact hij (Fin.ext (by exact_mod_cast hval.symm))
      simp [hz, hij]
  exact hchar.trans hdelta

/-- Exact first marginal for the instantiated actual CDF orbitals. -/
theorem harrimanCell_slater_density {n : ℕ} (b : ℝ × Y → ℝ)
    (hb : Measurable b) (hI : Integrable (fun z => b z ^ 2) (volume.prod ν))
    (hNorm : (∫ z, b z ^ 2 ∂(volume.prod ν)) = 1)
    {g : ℝ → ℝ} (hgC : Continuous g)
    (hgAE : axisMarginal (ν := ν) b =ᵐ[volume] g) (z : ℝ × Y) :
    ((n+1 : ℕ) : ℝ) *
      (∫ y : Fin n → ℝ × Y,
        Complex.normSq (normalizedSlater (harrimanCell (ν := ν) b) (Fin.cons z y))
          ∂(Measure.pi (fun _ : Fin n => volume.prod ν))) = ((n+1 : ℕ) : ℝ) * b z ^ 2 := by
  rw [normalizedSlater_first_density (harrimanCell (ν := ν) b)
      (integrable_cell_pair b hb hI hgC hgAE) (harrimanCell_gram b hb hI hNorm hgC hgAE) z]
  simp [harrimanCell, Complex.normSq_mul, Complex.normSq_ofReal, phase_normSq, pow_two,
    Finset.sum_const, nsmul_eq_mul]

end Cell
end FermionicReservoir
