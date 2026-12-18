import GinibreBulkPhysicalBasis
import GinibreBulkPlancherel

open MeasureTheory Polynomial
open scoped Real SchwartzMap BigOperators ContDiff

namespace GinibreWall

noncomputable def bulkWeightedPoly (c : ℝ) (P : ℝ[X]) (x : ℝ) :=
  P.eval x * Real.exp (-c*x^2)

lemma bulkWeightedPoly_deriv (c : ℝ) (P : ℝ[X]) :
    deriv (bulkWeightedPoly c P) =
      bulkWeightedPoly c (P.derivative - C (2*c) * X * P) := by
  funext x
  have h := (P.hasDerivAt x).mul
    ((((hasDerivAt_id x).pow 2).const_mul (-c)).exp)
  have h' := h.deriv
  change deriv (bulkWeightedPoly c P) x = _ at h'
  rw [h', bulkWeightedPoly]
  simp only [id_eq, Pi.pow_apply, eval_sub, eval_mul, eval_C, eval_X]
  ring

lemma bulkWeightedPoly_iter (c : ℝ) (P : ℝ[X]) (n : ℕ) :
    ∃ Q : ℝ[X], iteratedDeriv n (bulkWeightedPoly c P) = bulkWeightedPoly c Q := by
  induction n with
  | zero => exact ⟨P, by simp⟩
  | succ n ih =>
    obtain ⟨Q,hQ⟩ := ih
    rw [iteratedDeriv_succ, hQ, bulkWeightedPoly_deriv]
    exact ⟨_,rfl⟩

lemma bulk_gaussian_weighted_power_bound (c : ℝ) (hc : 0 < c) (m : ℕ) (x : ℝ) :
    |x|^m * Real.exp (-c*x^2) ≤ 1 + (m.factorial : ℝ) / c^m := by
  have hx : c*x^2 ≥ 0 := by positivity
  have h1 : |x|^m ≤ 1 + (x^2)^m := by
    rw [← sq_abs, pow_right_comm]
    nlinarith [sq_nonneg (|x|^m)]
  have h2 : (x^2)^m * Real.exp (-c*x^2) ≤ (m.factorial : ℝ) / c^m := by
    have hh := Real.pow_div_factorial_le_exp (c*x^2) hx m
    rw [mul_pow, div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))] at hh
    rw [le_div_iff₀ (by positivity)]
    have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-c*x^2)).le
    have hE : Real.exp (c*x^2) * Real.exp (-c*x^2) = 1 := by
      rw [← Real.exp_add]
      rw [show c*x^2 + -c*x^2 = 0 by ring, Real.exp_zero]
    nlinarith [show Real.exp (c*x^2) * ↑m.factorial * Real.exp (-c*x^2) =
      (m.factorial : ℝ) by linear_combination (m.factorial : ℝ) * hE]
  have h3 : Real.exp (-c*x^2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ (1 + (x^2)^m) * Real.exp (-c*x^2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add h3 h2

noncomputable def bulkWeightedPolySchwartz (c : ℝ) (hc : 0 < c) (P : ℝ[X]) : 𝓢(ℝ, ℝ) where
  toFun := bulkWeightedPoly c P
  smooth' := by
    unfold bulkWeightedPoly
    simp_rw [eval_eq_sum_range]
    fun_prop
  decay' := by
    intro k n
    obtain ⟨Q, hQ⟩ := bulkWeightedPoly_iter c P n
    refine ⟨∑ j ∈ Finset.range (Q.natDegree+1),
      |Q.coeff j| * (1 + ((k + j).factorial : ℝ) / c^(k+j)), ?_⟩
    intro x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hQ, bulkWeightedPoly,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      eval_eq_sum_range]
    have hh := Finset.abs_sum_le_sum_abs (s := Finset.range (Q.natDegree+1))
      (f := fun j => Q.coeff j * x^j)
    calc
      _ ≤ |x|^k * ((∑ j ∈ Finset.range (Q.natDegree+1), |Q.coeff j * x^j|) *
          Real.exp (-c*x^2)) := by gcongr
      _ = ∑ j ∈ Finset.range (Q.natDegree+1),
          |Q.coeff j| * (|x|^(k+j) * Real.exp (-c*x^2)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_pow, pow_add]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (bulk_gaussian_weighted_power_bound c hc (k+j) x) (abs_nonneg _))

lemma bulk_add_const_temperate (t : ℝ) : Function.HasTemperateGrowth (fun x : ℝ => x+t) := by
  apply Function.HasTemperateGrowth.of_fderiv (k := 1) (C := 1+|t|)
  · have he : fderiv ℝ (fun x : ℝ => x+t) = fun _ => ContinuousLinearMap.id ℝ ℝ := by
      funext x
      exact (hasFDerivAt_id x).add_const t |>.fderiv
    rw [he]
    exact Function.HasTemperateGrowth.const _
  · fun_prop
  · intro x
    simp only [pow_one, Real.norm_eq_abs]
    have h := abs_add_le x t
    nlinarith [abs_nonneg t, abs_nonneg x]

lemma bulk_add_const_isometry (t : ℝ) : Isometry (fun x : ℝ => x+t) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [Real.dist_eq]

noncomputable def bulkHermiteSchwartzReal (N : ℝ) (hN : 0 < N) (k : ℕ) : 𝓢(ℝ, ℝ) :=
  bulkWeightedPolySchwartz (N/2) (by positivity)
    (C (Real.sqrt (wallNorm N k))⁻¹ * bulkHermPoly N k)

lemma bulkHermiteSchwartzReal_apply (N : ℝ) (hN : 0 < N) (k : ℕ) (x : ℝ) :
    bulkHermiteSchwartzReal N hN k x = bulkGaussian N x * pN N k x / Real.sqrt (wallNorm N k) := by
  change bulkWeightedPoly _ _ _ = _
  rw [bulkWeightedPoly, eval_mul, eval_C, bulkHermPoly_eval, bulkGaussian]
  rw [show -(N/2)*x^2 = -N*x^2/2 by ring]
  ring

noncomputable def bulkPhysicalSchwartzReal (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (bulk_add_const_temperate (N*y₀))
    (bulk_add_const_isometry (N*y₀)).antilipschitz (bulkHermiteSchwartzReal N⁻¹ (inv_pos.mpr hN) k)

noncomputable def bulkSchwartzCastReal (q : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (Function.HasTemperateGrowth.const (E := ℝ) (1 : ℂ)) q

lemma bulkSchwartzCastReal_apply (q : 𝓢(ℝ, ℝ)) (x : ℝ) :
    bulkSchwartzCastReal q x = (q x : ℂ) := by
  change q x • (1 : ℂ) = _
  simp [Complex.real_smul]

noncomputable def bulkPhysicalSchwartz (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) : 𝓢(ℝ, ℂ) :=
  bulkSchwartzCastReal (bulkPhysicalSchwartzReal N hN y₀ k)

theorem bulkPhysicalSchwartz_apply (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) (v : ℝ) :
    bulkPhysicalSchwartz N hN y₀ k v = bulkPhysicalValue N y₀ k v := by
  rw [bulkPhysicalSchwartz, bulkSchwartzCastReal_apply]
  change ((bulkHermiteSchwartzReal N⁻¹ (inv_pos.mpr hN) k (v+N*y₀) : ℝ) : ℂ) = _
  rw [bulkHermiteSchwartzReal_apply]
  rfl

theorem bulkPhysicalBasis_toLp (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) :
    bulkPhysicalBasis N hN y₀ k = bulkSchwartzLp (bulkPhysicalSchwartz N hN y₀ k) := by
  apply Lp.ext
  have hh : (⇑(bulkSchwartzLp (bulkPhysicalSchwartz N hN y₀ k))) =ᵐ[volume]
      bulkPhysicalValue N y₀ k :=
    (SchwartzMap.coeFn_toLp (bulkPhysicalSchwartz N hN y₀ k) 2 volume).mono
      (fun x hx => hx.trans (bulkPhysicalSchwartz_apply N hN y₀ k x))
  exact (bulkPhysicalBasis_ae N hN y₀ k).trans (Filter.EventuallyEq.symm hh)

#print axioms bulkWeightedPolySchwartz
#print axioms bulkPhysicalBasis_toLp

end GinibreWall
