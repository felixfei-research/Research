import WassersteinQuarticLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

theorem scalar_hermite_power_integrable (k : ℕ) :
    Integrable (fun x => hermiteScalar x^k) (gaussianReal 0 1) := by
  have hx (x : ℝ) : hermiteScalar x ^ k =
      ∑ j ∈ Finset.range (k+1), ((-1:ℝ)^(k-j)*(Nat.choose k j : ℝ)) * x ^ (2*j) := by
    rw [show hermiteScalar x=x^2+(-1) by unfold hermiteScalar; ring,add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_mul]
    ac_rfl
  simp_rw [hx]
  exact integrable_finset_sum _ (fun j _ => (integrable_std_power (2*j)).const_mul _)

theorem actual_scalar_hermite_second :
    (∫ x, hermiteScalar x ^ (2:ℕ) ∂gaussianReal 0 1) = 2 := by
  have e (x : ℝ) : hermiteScalar x ^ (2:ℕ) = x^4-2*x^2+1 := by unfold hermiteScalar; ring
  have h2 := (integrable_std_power 2).const_mul 2
  simp_rw [e]
  have h42 : Integrable (fun x : ℝ => x^4-2*x^2) (gaussianReal 0 1) :=
    (integrable_std_power 4).sub h2
  rw [integral_add h42 (integrable_const _), integral_sub (integrable_std_power 4) h2,integral_const_mul]
  have a : stdMom 2 = 1 := by simpa using stdMom_recurrence 0
  have b : stdMom 4 = 3 := by simpa [a] using stdMom_recurrence 2
  change stdMom 4 - 2*stdMom 2 + _ = 2
  norm_num [a,b]

theorem actual_gaussian_quartic_baseline :
    eLpNorm unscaledHermite 4 gaussian2 ^ (4:ℕ) = 128 := by
  let F (x : ℝ) := hermiteScalar x ^ (4:ℕ)
  let G (x : ℝ) := hermiteScalar x ^ (2:ℕ)
  let μ := gaussianReal 0 1
  have hF : Integrable F μ := scalar_hermite_power_integrable 4
  have hG : Integrable G μ := scalar_hermite_power_integrable 2
  have p (z : Plane) : ‖unscaledHermite z‖ ^ (4:ℕ) =
      F z.1 * 1 + 2 * (G z.1 * G z.2) + 1 * F z.2 := by
    rw [unscaledHermite,E2_norm,show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
    dsimp [F,G]
    ring
  have I : (∫ z, ‖unscaledHermite z‖ ^ (4:ℕ) ∂gaussian2) = 128 := by
    change (∫ z, ‖unscaledHermite z‖ ^ (4:ℕ) ∂μ.prod μ) = 128
    simp_rw [p]
    have H1 := hF.mul_prod (integrable_const (μ := μ) (1:ℝ))
    have H2 := (hG.mul_prod hG).const_mul 2
    have H3 := (integrable_const (μ := μ) (1:ℝ)).mul_prod hF
    have H12 : Integrable (fun z : Plane => F z.1 * 1 + 2 * (G z.1 * G z.2)) (μ.prod μ) :=
      H1.add H2
    rw [integral_add H12 H3, integral_add H1 H2, integral_const_mul,
      integral_prod_mul F (fun _ => 1), integral_prod_mul G G,
      integral_prod_mul (fun _ => 1) F]
    norm_num [F,G,μ,actual_hermite_fourth_scalar,actual_scalar_hermite_second]
  have int : Integrable (fun z => ‖unscaledHermite z‖^(4:ℕ)) gaussian2 := by
    simp_rw [p]
    exact ((hF.mul_prod (integrable_const 1)).add ((hG.mul_prod hG).const_mul 2)).add
      ((integrable_const 1).mul_prod hF)
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  have e : (∫⁻ z, ‖unscaledHermite z‖ₑ ^ (4:ℕ) ∂gaussian2) =
      ENNReal.ofReal (∫ z, ‖unscaledHermite z‖ ^ (4:ℕ) ∂gaussian2) := by
    rw [ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => by positivity)]
    apply lintegral_congr
    intro z
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rw [e,I]
  norm_num

theorem actual_iid_quantitative_quartic_gap
    (monotone_scalar_transport : ScalarMonotoneFourth)
    (bonis_scalar_fifth_moment : ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) 5 (gaussianReal 0 1) ≤ M) :
    let L (n : ℕ) := ENNReal.ofReal (Real.sqrt (n+1:ℕ)) *
      actualWasserstein 4 gaussian2 (pairedIID (n+1))
    let Q (n : ℕ) := (L n / ENNReal.ofReal hermiteA)^4
    (120:ℝ≥0∞) ≤ liminf Q atTop ∧ liminf Q atTop ≤ limsup Q atTop ∧
      limsup Q atTop ≤ ENNReal.ofReal (8330117/65536) ∧
      ENNReal.ofReal (8330117/65536) < (128:ℝ≥0∞) ∧
      eLpNorm unscaledHermite 4 gaussian2 ^ (4:ℕ) = 128 := by
  have eq : scaledActualWp 4 = fun n : ℕ =>
      ENNReal.ofReal (Real.sqrt (n+1:ℕ)) * actualWasserstein 4 gaussian2 (pairedIID (n+1)) := by
    funext n
    simp [scaledActualWp,scale,explicit_paired_iid_law]
  dsimp only
  simp_rw [← congrFun eq]
  refine ⟨actual_quantitative_liminf monotone_scalar_transport bonis_scalar_fifth_moment,
    liminf_le_limsup, actual_quantitative_limsup bonis_scalar_fifth_moment, ?_,
    actual_gaussian_quartic_baseline⟩
  rw [show (128:ℝ≥0∞) = ENNReal.ofReal 128 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

#print axioms actual_gaussian_quartic_baseline
#print axioms actual_iid_quantitative_quartic_gap
end HermiteGap
