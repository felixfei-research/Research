import GinibreBulkOfficialDensity
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Set
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

def bulkHalfPlane : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0:ℝ))).prod volume

def bulkModeBasisVector (n : ℕ) (y₀ u : ℝ) (i : Fin (n+1)) : BulkL2 :=
  bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
    (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ i.val)

def bulkWeightedModeSchwartz (n : ℕ) (y₀ a u : ℝ) (i : Fin (n+1)) : 𝓢(ℝ, ℂ) :=
  ((bulkFactor n a u:ℝ):ℂ) • bulkFiniteSchwartz n y₀ (bulkModeBasisVector n y₀ u i)

lemma bulkWeightedModeSchwartz_apply (n : ℕ) (y₀ a u v : ℝ) (i : Fin (n+1)) :
    bulkWeightedModeSchwartz n y₀ a u i v = bulkOfficialPhi n y₀ a u v i := by
  have h := bulk_actual_finite_column_mode n y₀ u v i
  unfold bulkFiniteEval at h
  rw [← bulkFiniteTranslation_adjoint, ContinuousLinearMap.adjoint_inner_left, bulkRawEvaluationVector_apply] at h
  unfold bulkWeightedModeSchwartz bulkOfficialPhi
  rw [SchwartzMap.smul_apply,smul_eq_mul]
  change _ * bulkFiniteSchwartz n y₀ _ v = _
  rw [show bulkFiniteSchwartz n y₀ (bulkModeBasisVector n y₀ u i) v = _ from h,
    Complex.ofReal_mul,mul_assoc]

lemma bulkModeBasisVector_projected (n : ℕ) (y₀ u : ℝ) (i : Fin (n+1)) :
    bulkPN n y₀ (bulkBandThreshold 2) (bulkModeBasisVector n y₀ u i) = bulkModeBasisVector n y₀ u i := by
  unfold bulkModeBasisVector
  rw [← bulkFiniteEmbedding_unit n y₀ i, bulkFiniteTranslation_embedding]
  apply (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr.injective
  ext j
  change bulkBN n y₀ _ j = bulkBN n y₀ _ j
  rw [bulk_actual_first_n_projection]
  by_cases hj : j < n+1
  · simp [hj]
  · rw [if_neg hj,bulkFiniteEmbedding_coeff,dif_neg hj]

lemma bulkWeightedModeSchwartz_toLp (n : ℕ) (y₀ a u : ℝ) (i : Fin (n+1)) :
    bulkSchwartzLp (bulkWeightedModeSchwartz n y₀ a u i) =
      ((bulkFactor n a u:ℝ):ℂ) • bulkModeBasisVector n y₀ u i := by
  rw [bulkWeightedModeSchwartz,map_smul,bulkFiniteSchwartz_toLp,bulkModeBasisVector_projected]

lemma bulkOfficialPhi_slice_pair (n : ℕ) (y₀ a u : ℝ) (i j : Fin (n+1)) :
    (∫ v : ℝ, star (bulkOfficialPhi n y₀ a u v i)*bulkOfficialPhi n y₀ a u v j) =
      ((Real.exp (-2*a*u-u^2/bulkN n):ℝ):ℂ) *
        ⟪bulkModeBasisVector n y₀ u i,bulkModeBasisVector n y₀ u j⟫_ℂ := by
  let gi := bulkWeightedModeSchwartz n y₀ a u i
  let gj := bulkWeightedModeSchwartz n y₀ a u j
  have h : (∫ v : ℝ, star (bulkOfficialPhi n y₀ a u v i)*bulkOfficialPhi n y₀ a u v j) =
      ⟪bulkSchwartzLp gi,bulkSchwartzLp gj⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp gi 2 volume,SchwartzMap.coeFn_toLp gj 2 volume] with v h₁ h₂
    change bulkSchwartzLp gi v = _ at h₁
    change bulkSchwartzLp gj v = _ at h₂
    rw [h₁,h₂,show gi v = _ from bulkWeightedModeSchwartz_apply _ _ _ _ _ _,
      show gj v = _ from bulkWeightedModeSchwartz_apply _ _ _ _ _ _,RCLike.inner_apply, mul_comm]
    rfl
  rw [h,show bulkSchwartzLp gi = _ from bulkWeightedModeSchwartz_toLp _ _ _ _ _,
      show bulkSchwartzLp gj = _ from bulkWeightedModeSchwartz_toLp _ _ _ _ _,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul]
  congr 2
  unfold bulkFactor
  rw [← Real.exp_add]
  congr 1
  ring

lemma bulkOfficialPhi_measurable (n : ℕ) (y₀ a : ℝ) (i : Fin (n+1)) :
    Measurable (fun q : ℝ × ℝ => bulkOfficialPhi n y₀ a q.1 q.2 i) := by
  unfold bulkOfficialPhi bulkFactor shiftedMode bulkChart gaussFactor
  fun_prop

lemma bulkOfficialPhi_pair_integrable (n : ℕ) (y₀ a : ℝ) (i j : Fin (n+1)) :
    Integrable (fun q : ℝ × ℝ => star (bulkOfficialPhi n y₀ a q.1 q.2 i) *
      bulkOfficialPhi n y₀ a q.1 q.2 j) bulkHalfPlane := by
  let f := fun q : ℝ × ℝ => star (bulkOfficialPhi n y₀ a q.1 q.2 i) * bulkOfficialPhi n y₀ a q.1 q.2 j
  have hm : Measurable f := ((RCLike.continuous_conj (K := ℂ)).measurable.comp
    (bulkOfficialPhi_measurable n y₀ a i)).mul (bulkOfficialPhi_measurable n y₀ a j)
  unfold bulkHalfPlane
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [] with u
    let gi := bulkWeightedModeSchwartz n y₀ a u i
    let gj := bulkWeightedModeSchwartz n y₀ a u j
    apply (L2.integrable_inner (𝕜 := ℂ) (bulkSchwartzLp gi) (bulkSchwartzLp gj)).congr
    filter_upwards [SchwartzMap.coeFn_toLp gi 2 volume,SchwartzMap.coeFn_toLp gj 2 volume] with v h₁ h₂
    change bulkSchwartzLp gi v = gi v at h₁
    change bulkSchwartzLp gj v = gj v at h₂
    rw [h₁,h₂,show gi v = _ from bulkWeightedModeSchwartz_apply _ _ _ _ _ _,
      show gj v = _ from bulkWeightedModeSchwartz_apply _ _ _ _ _ _,RCLike.inner_apply]
    unfold f
    rw [mul_comm]
    rfl

  · let w := fun u : ℝ => Real.exp ((2*√2-2*a)*u-u^2/bulkN n)
    have hw : Integrable w := by
      have g := integrable_cexp_quadratic (b := ((bulkN n)⁻¹:ℝ)) (by simpa using inv_pos.mpr (bulkN_pos n))
        ((2*√2-2*a:ℝ):ℂ) 0
      apply g.norm.congr
      filter_upwards [] with u
      rw [Complex.norm_exp]
      congr 1
      push_cast
      simp [Complex.mul_re,div_eq_mul_inv, ← Complex.ofReal_pow]
      field_simp [(bulkN_pos n).ne']
      <;> ring
    apply hw.integrableOn.mono' hm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    let gi := bulkWeightedModeSchwartz n y₀ a u i
    let gj := bulkWeightedModeSchwartz n y₀ a u j
    have hb (k : Fin (n+1)) : ‖bulkSchwartzLp (bulkWeightedModeSchwartz n y₀ a u k)‖ ≤
        bulkFactor n a u * Real.exp (u*√2) := by
      rw [bulkWeightedModeSchwartz_toLp,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ bulkFactor n a u from (Real.exp_pos _).le)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh := bulkFiniteTranslation_bound (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
        (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ k.val)
      rwa [abs_of_pos hu, (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).orthonormal.1, mul_one] at hh
    have hs : (∫ v, ‖f (u,v)‖) ≤ ‖bulkSchwartzLp gi‖*‖bulkSchwartzLp gj‖ := by
      have hreal := integral_mul_le_Lp_mul_Lq_of_nonneg
        (show Real.HolderConjugate 2 2 by rw [Real.holderConjugate_iff]; norm_num)
        (Eventually.of_forall fun v => norm_nonneg (gi v)) (Eventually.of_forall fun v => norm_nonneg (gj v))
        (by simpa using (gi.memLp 2 volume).norm) (by simpa using (gj.memLp 2 volume).norm)
      have hn (g : 𝓢(ℝ, ℂ)) : (∫ x : ℝ, ‖g x‖ ^ 2) = ‖bulkSchwartzLp g‖^2 := by
        rw [bulkL2_normSq_integral]
        apply integral_congr_ae
        filter_upwards [SchwartzMap.coeFn_toLp g 2 volume] with v hv
        change bulkSchwartzLp g v = g v at hv
        rw [hv]
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow,hn,Real.sqrt_sq (norm_nonneg _)] at hreal
      convert hreal using 1
      apply integral_congr_ae
      filter_upwards [] with v
      unfold f
      rw [norm_mul,norm_star,← show gi v = _ from bulkWeightedModeSchwartz_apply _ _ _ _ _ _,
        ← show gj v = _ from bulkWeightedModeSchwartz_apply _ _ _ _ _ _]
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine hs.trans ((mul_le_mul (hb i) (hb j) (norm_nonneg _) (by unfold bulkFactor; positivity)).trans_eq ?_)
    unfold w bulkFactor
    simp_rw [← Real.exp_add]
    congr 1
    ring

theorem bulk_actual_physical_columns_gram (n : ℕ) (y₀ a : ℝ) (i j : Fin (n+1)) :
    (∫ q : ℝ × ℝ, star (bulkOfficialPhi n y₀ a q.1 q.2 i)*bulkOfficialPhi n y₀ a q.1 q.2 j
      ∂bulkHalfPlane) = wallGramExp (n+1) (bulkN n) a i j := by
  unfold bulkHalfPlane
  rw [integral_prod _ (bulkOfficialPhi_pair_integrable n y₀ a i j)]
  simp_rw [bulkOfficialPhi_slice_pair]
  rw [← bulk_actual_official_gram_entry _ y₀,bulkFiniteGram_inner_formula]
  rfl

#print axioms bulk_actual_physical_columns_gram
end
end GinibreWall
