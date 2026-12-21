import SteklovActualThinFiniteCount

/-!
Thin-regime upper slope for the *literal physical* negative-index cap.
The finite mesh is fixed first from the requested error, and only then
is the index sent to infinity. A classical Steklov min–max identification
can instantiate the cap; it is not assumed to be proved here.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace SharpSteklov
namespace DiameterAlignedBody

/-- Negative-index upper cap for the genuine physical body form, tested on
finite-dimensional continuous weak-H¹ representatives for which nonzero
vectors remain nonzero in the interior a.e. quotient. -/
def ActualTrialIndexCap (K : DiameterAlignedBody) (t : ℝ) (n : ℕ) : Prop :=
  ∀ V : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ V →
    (∀ v ∈ V, EuclideanWeakH1 (interior K.carrier) v ∧ ∃ L,LipschitzOnWith L v K.carrier) →
    (∀ v ∈ V, v ≠ 0 → K.actualSteklovProbeForm t v < 0) →
    (∀ v ∈ V, v ≠ 0 →
      ¬ v =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) →
    Module.finrank ℝ V ≤ n

theorem actual_thin_convex_upper_slope_of_index_cap
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (hT : ∀ n, 0 < t n)
    (hCap : ∀ n, (K n).ActualTrialIndexCap (t n) n)
    (hWidth : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ x ∈ Icc (0 : ℝ) 1, (K n).width x ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, t n ≤ (Real.pi/stripAlpha + δ)*(n : ℝ) := by
  let c := Real.pi/stripAlpha
  have hc : 0 < c := div_pos Real.pi_pos stripAlpha_positive
  let e := min (1/4 : ℝ) (δ/(24*c))
  have he : 0 < e := lt_min (by norm_num) (div_pos hδ (mul_pos (by norm_num) hc))
  have he₄ : e ≤ (1/4 : ℝ) := min_le_left _ _
  have he₂ : e < (1/2 : ℝ) := he₄.trans_lt (by norm_num)
  have hTrim : 0 < 1-2*e := by linarith
  have hA : 0 < 1+4*e := by linarith
  let B := Real.pi*(1+4*e)/((1-2*e)*stripAlpha)
  have hB : 0 < B := div_pos (mul_pos Real.pi_pos hA) (mul_pos hTrim stripAlpha_positive)
  let M := c+δ/2
  have hM : 0 < M := add_pos hc (div_pos hδ (by norm_num))
  have hBbound : B ≤ M := by
    have heδ : e*(24*c) ≤ δ :=
      (le_div_iff₀ (mul_pos (by norm_num) hc)).mp (min_le_right _ _)
    have hRatio : (1+4*e)/(1-2*e) ≤ 1+12*e := by
      apply (div_le_iff₀ hTrim).2
      apply sub_nonneg.mp
      have hI : (1+12*e)*(1-2*e)-(1+4*e) = 24*e*(1/4-e) := by ring
      rw [hI]
      exact mul_nonneg (mul_nonneg (by norm_num) he.le) (sub_nonneg.mpr he₄)
    have hFactor : B = c*((1+4*e)/(1-2*e)) := by
      dsimp only [B,c]
      field_simp [hTrim.ne',stripAlpha_positive.ne'] <;> ring
    rw [hFactor]
    exact (mul_le_mul_of_nonneg_left hRatio hc.le).trans (by
      change c*(1+12*e) ≤ c+δ/2
      nlinarith only [heδ])
  obtain ⟨m,hm⟩ := exists_nat_gt (1/e^3)
  have hmR : 0 < (m : ℝ) := (div_pos zero_lt_one (pow_pos he 3)).trans hm
  have hm0 : m ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero] at hmR
    exact (lt_irrefl 0) hmR
  have hMesh : diamMeshStep e m/e^2 ≤ e := by
    have hmCube : 1 < (m : ℝ)*e^3 :=
      (div_lt_iff₀ (pow_pos he 3)).mp hm
    have hDen : 0 < (m : ℝ)*e^2 := mul_pos hmR (sq_pos_of_pos he)
    unfold diamMeshStep
    rw [div_div]
    apply (div_le_iff₀ hDen).2
    calc
      _ ≤ 1 := by linarith
      _ ≤ _ := hmCube.le.trans_eq (by ring)
  obtain ⟨N,hN⟩ := exists_nat_gt (M*(2*(m : ℝ))/(δ/2))
  have hNEventually : ∀ᶠ n : ℕ in atTop, N ≤ n := eventually_ge_atTop N
  have hWE := hWidth (e*e/2) (div_pos (mul_pos he he) (by norm_num))
  filter_upwards [hNEventually,hWE] with n hn hw
  have hThinMesh (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 2*(K n).width x/e ≤ e := by
    apply (div_le_iff₀ he).2
    nlinarith only [hw x hx]
  obtain ⟨W,hFin,_,hRank,hAdmissible,hNeg,hAE⟩ :=
    (K n).actual_convex_uniform_mesh_D_count he he₂ hm0 he.le he₂.le (hT n) hMesh hThinMesh
  have hNrank : (Module.finrank ℝ W : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hCap n W hFin hAdmissible hNeg hAE
  have hBound : (1-2*e)*(t n/(1+4*e))/Real.pi*stripAlpha ≤ (n : ℝ)+2*(m : ℝ) := by
    linarith [hRank.trans hNrank]
  have hMultiply : B*((1-2*e)*(t n/(1+4*e))/Real.pi*stripAlpha) = t n := by
    have hCancel (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) : y/x*(x*z/y) = z := by
      rw [div_mul_div_comm]
      apply (div_eq_iff (mul_ne_zero hx hy)).2
      ring
    have hRegroup : (1-2*e)*(t n/(1+4*e))/Real.pi*stripAlpha =
        ((1-2*e)*stripAlpha*(t n))/(Real.pi*(1+4*e)) := by
      rw [← div_div]
      ring
    rw [hRegroup]
    exact hCancel ((1-2*e)*stripAlpha) (Real.pi*(1+4*e)) (t n)
      (mul_ne_zero hTrim.ne' stripAlpha_positive.ne') (mul_ne_zero Real.pi_ne_zero hA.ne')
  have htBound := mul_le_mul_of_nonneg_left hBound hB.le
  rw [hMultiply] at htBound
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hBig : M*(2*(m : ℝ)) ≤ (δ/2)*(n : ℝ) := by
    calc
      _ ≤ (N : ℝ)*(δ/2) := ((div_lt_iff₀ (div_pos hδ (by norm_num))).mp hN).le
      _ ≤ (n : ℝ)*(δ/2) := mul_le_mul_of_nonneg_right hnR (by positivity)
      _ = _ := mul_comm _ _
  change t n ≤ (c+δ)*(n : ℝ)
  calc
    _ ≤ B*((n : ℝ)+2*(m : ℝ)) := htBound
    _ ≤ M*((n : ℝ)+2*(m : ℝ)) := mul_le_mul_of_nonneg_right hBbound (by positivity)
    _ = M*(n : ℝ)+M*(2*(m : ℝ)) := by ring
    _ ≤ _ := by
      dsimp only [M] at hBig ⊢
      nlinarith only [hBig]

#print axioms actual_thin_convex_upper_slope_of_index_cap

end DiameterAlignedBody
end SharpSteklov
