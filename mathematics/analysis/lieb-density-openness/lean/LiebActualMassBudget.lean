import LiebActualResidualGradientLocality
import Mathlib.MeasureTheory.Integral.Prod

/-! The budget of the actual off-diagonal lift: the all-kept component
loses at most the sum of the per-coordinate slack masses, and the
particular δ and ℓ allow the residual mass to be paid at scale ℓ. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem finite_product_deficit_le_sum
    {ι : Type*} (A : Finset ι) (f : ι→ℝ)
    (h0 : ∀ j∈A,0≤f j) (h1 : ∀ j∈A,f j≤1) :
    1-(∏ j∈A,f j)≤∑ j∈A,(1-f j) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    have h0a := h0 a (Finset.mem_insert_self _ _)
    have h1a := h1 a (Finset.mem_insert_self _ _)
    have hS0 (j) (hj : j∈S) := h0 j (Finset.mem_insert_of_mem hj)
    have hS1 (j) (hj : j∈S) := h1 j (Finset.mem_insert_of_mem hj)
    have hP := Finset.prod_le_one hS0 hS1
    have h := ih hS0 hS1
    have hmul := mul_le_of_le_one_left (sub_nonneg.mpr hP) h1a
    nlinarith only [h,hmul]

theorem actual_all_kept_mass_deficit
    {d n q : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (δ : ℝ) (r s : Position d→ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x)
    (Ψ : Config d (n+1)→Spin q (n+1)→K) (X : Config d (n+1)) :
    spinMass (Ψ X)-spinMass (headKeptWave δ r s (fun _=>0) Ψ X) ≤
      ∑ j : Fin (n+1), (1-(slackTheta δ (r (X j)) (s (X j)))^2) * spinMass (Ψ X) := by
  let f (j : Fin (n+1)) := (slackTheta δ (r (X j)) (s (X j)))^2
  have h0 (j) (hj : j∈(Finset.univ : Finset (Fin (n+1)))) : 0≤f j := sq_nonneg _
  have h1 (j) (hj : j∈(Finset.univ : Finset (Fin (n+1)))) : f j≤1 := by
    have h := actual_slack_partition_bounds δ (r (X j)) (s (X j)) hδ hδ₁ (hr _) (hs _)
    simpa only [f,one_pow] using (sq_le_sq₀ h.1 zero_le_one).mpr h.2.1
  have hfactor : (headKeptFactor δ r s (fun _=>0) X)^2=(∏ j,f j) := by
    simp [headKeptFactor,slackFactor,Fin.prod_univ_succ,Finset.prod_pow,mul_pow,f]
  unfold headKeptWave
  rw [actual_spinMass_real_scaled,hfactor,←Finset.sum_mul]
  change spinMass (Ψ X)-(∏ j,f j)*spinMass (Ψ X)≤(∑ j,(1-f j))*spinMass (Ψ X)
  have he : spinMass (Ψ X)-(∏ j,f j)*spinMass (Ψ X)=(1-(∏ j,f j))*spinMass (Ψ X) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (finite_product_deficit_le_sum Finset.univ f h0 h1)
    (actual_spinMass_nonnegative _)

theorem actual_slack_scale_rates
    (E : ℕ→ℝ) (hE : ∀ n,0<E n) (hlim : Tendsto E atTop (𝓝 0)) :
    let δ (n : ℕ) := min (1/2:ℝ) (Real.sqrt (E n))
    let ell (n : ℕ) := Real.sqrt (Real.sqrt (E n))
    (∀ n,0<δ n ∧ δ n≤1/2 ∧ 0<ell n) ∧
      Tendsto δ atTop (𝓝 0) ∧ Tendsto ell atTop (𝓝 0) ∧
      Tendsto (fun n=>E n/δ n) atTop (𝓝 0) ∧
      Tendsto (fun n=>E n/(ell n)^2) atTop (𝓝 0) := by
  let δ (n : ℕ) := min (1/2:ℝ) (Real.sqrt (E n))
  let ell (n : ℕ) := Real.sqrt (Real.sqrt (E n))
  have hroot := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hlim
  rw [Real.sqrt_zero] at hroot
  have hroot' : Tendsto (fun n=>Real.sqrt (E n)) atTop (𝓝 0) := hroot
  have hroot2 := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hroot'
  rw [Real.sqrt_zero] at hroot2
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,min_eq_right (by norm_num : (0:ℝ)≤1/2)] using
      (tendsto_const_nhds (x:=(1/2:ℝ))).min hroot'
  have hsmall : ∀ᶠ n in atTop, Real.sqrt (E n)<1/2 := hroot'.eventually (gt_mem_nhds (by norm_num))
  have hD : Tendsto (fun n=>E n/δ n) atTop (𝓝 0) := by
    apply hroot'.congr'
    filter_upwards [hsmall] with n hn
    unfold δ
    rw [min_eq_right hn.le]
    apply (eq_div_iff (Real.sqrt_pos.2 (hE n)).ne').2
    simpa only [pow_two] using Real.sq_sqrt (hE n).le
  have hL : Tendsto (fun n=>E n/(ell n)^2) atTop (𝓝 0) := by
    apply hroot'.congr'
    filter_upwards [] with n
    unfold ell
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    apply (eq_div_iff (Real.sqrt_pos.2 (hE n)).ne').2
    simpa only [pow_two] using Real.sq_sqrt (hE n).le
  exact ⟨fun n=>⟨lt_min (by norm_num) (Real.sqrt_pos.2 (hE n)),min_le_left _ _,
    Real.sqrt_pos.2 (Real.sqrt_pos.2 (hE n))⟩,hδlim,hroot2,hD,hL⟩

theorem actual_scaled_residual_mass_vanishes
    (E B : ℕ→ℝ) (C : ℝ) (hE : ∀ n,0<E n) (hlim : Tendsto E atTop (𝓝 0))
    (hB : ∀ n,0≤B n ∧ B n≤C*E n) :
    Tendsto (fun n=>B n/(Real.sqrt (Real.sqrt (E n)))^2) atTop (𝓝 0) := by
  have hscale := (actual_slack_scale_rates E hE hlim).2.2.2.2
  have hC : Tendsto (fun n=>C*(E n/(Real.sqrt (Real.sqrt (E n)))^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul hscale
  apply squeeze_zero (fun n=>div_nonneg (hB n).1 (sq_nonneg _)) _ hC
  intro n
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (hB n).2 (sq_nonneg _)

#print axioms finite_product_deficit_le_sum
#print axioms actual_all_kept_mass_deficit
#print axioms actual_slack_scale_rates
#print axioms actual_scaled_residual_mass_vanishes
end
end LiebFiniteSpinSewing
