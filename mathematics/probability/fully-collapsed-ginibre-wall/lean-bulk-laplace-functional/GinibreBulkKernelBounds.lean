import GinibreBulkKernelFormula
import GinibreBulkGramHadamard

open MeasureTheory Filter Set Real Complex
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

lemma bulkFiniteGram_inner_formula (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e)
    (a : ℝ) (x y : BulkL2) :
    ⟪x,bulkFiniteGram N hN y₀ e he a y⟫_ℂ =
      ∫ u in Ioi 0, (Real.exp (-2*a*u-u^2/N):ℂ) *
        ⟪bulkFiniteTranslation N hN y₀ e he u x,bulkFiniteTranslation N hN y₀ e he u y⟫_ℂ := by
  unfold bulkFiniteGram
  rw [ContinuousLinearMap.integral_apply (bulkFiniteGramTerm_integrable _ _ _ _ _ _) y]
  let L := innerSL ℂ x
  have hi : IntegrableOn (fun u => bulkFiniteGramTerm N hN y₀ e he a u y) (Ioi 0) :=
    (ContinuousLinearMap.apply ℂ BulkL2 y).integrable_comp (bulkFiniteGramTerm_integrable _ _ _ _ _ _)
  change L (∫ u in Ioi 0, bulkFiniteGramTerm N hN y₀ e he a u y) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold L bulkFiniteGramTerm
  simp only [innerSL_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right]
  rw [← bulkFiniteTranslation_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rfl

def bulkKernelPairing (n : ℕ) (y₀ a : ℝ) : PositivePairing BulkL2 := by
  let G := bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) a
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have hG : ∀ x, c * ‖x‖^2 ≤ RCLike.re ⟪x,G x⟫_ℂ := by
    intro x
    apply bulkFiniteGram_coercive _ _ _ _ (by norm_num)
    unfold bulkN
    have hh : 0 ≤ (n:ℝ) := by positivity
    linarith
  have hU := bulkCoercive_isUnit G c hc hG
  have hGI (x : BulkL2) : G (Ring.inverse G x) = x := by
    rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel G hU,ContinuousLinearMap.one_apply]
  have hHerm (x y : BulkL2) : star ⟪x,G y⟫_ℂ = ⟪y,G x⟫_ℂ := by
    unfold G
    rw [bulkFiniteGram_inner_formula, bulkFiniteGram_inner_formula]
    change starRingEnd ℂ _ = _
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    exact inner_conj_symm _ _
  refine ⟨fun x y => ⟪x,Ring.inverse G y⟫_ℂ, ?_, ?_, ?_, ?_⟩
  · intro x y z
    dsimp
    rw [map_add,inner_add_right]
  · intro c x y
    dsimp
    rw [map_smul,inner_smul_right]
  · intro x y
    dsimp
    conv_lhs => rw [← hGI x]
    conv_rhs => rw [← hGI y]
    calc
      _ = ⟪Ring.inverse G y,G (Ring.inverse G x)⟫_ℂ := inner_conj_symm _ _
      _ = star ⟪Ring.inverse G x,G (Ring.inverse G y)⟫_ℂ := (hHerm _ _).symm
      _ = _ := inner_conj_symm _ _
  · intro x hx
    have hne : Ring.inverse G x ≠ 0 := by
      intro h
      apply hx
      rw [← hGI x,h,map_zero]
    have hn := norm_pos_iff.mpr hne
    have hp : 0 < c * ‖Ring.inverse G x‖^2 := by positivity
    have hh := hp.trans_le (hG (Ring.inverse G x))
    rw [hGI] at hh
    have heq := congrArg Complex.re (inner_conj_symm x (Ring.inverse G x))
    change (starRingEnd ℂ _).re = _ at heq
    rw [Complex.conj_re] at heq
    exact heq.symm ▸ hh

lemma bulkBoxMean_unit_norm (v : ℝ) : ‖bulkBoxMean v 1 (by norm_num)‖ = 1 := by
  unfold bulkBoxMean
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),Measure.real,Real.volume_Ioc,add_sub_cancel_left]
  norm_num

lemma bulkFiniteEval_uniform (n : ℕ) (y₀ u v : ℝ) :
    ‖bulkFiniteEval n y₀ u v‖ ≤ 3*Real.exp (|u| * √2) := by
  let A := bulkFiniteAvg n y₀ u v 1 (by norm_num)
  have hA : ‖A‖ ≤ Real.exp (|u| * √2) := by
    unfold A bulkFiniteAvg
    refine (bulkFiniteTranslationStar_bound _ _ _ _ _ _ _).trans ?_
    have hp := bulkDefFiniteCutoff_contracts (bulkN n) (bulkN_pos n) y₀ (bulkBandThreshold 2)
      (bulkBoxMean v 1 (by norm_num))
    rw [bulkBoxMean_unit_norm] at hp
    simpa using mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
  have hE := bulkFiniteEval_near_avg n y₀ u v 1 (by norm_num)
  change ‖bulkFiniteEval n y₀ u v - A‖ ≤ _ at hE
  rw [Real.sqrt_one,mul_one] at hE
  have htri := norm_add_le (bulkFiniteEval n y₀ u v - A) A
  rw [sub_add_cancel] at htri
  linarith

def bulkWeightedEval (n : ℕ) (y₀ a u v : ℝ) : BulkL2 :=
  ((bulkFactor n a u:ℝ):ℂ) • bulkFiniteEval n y₀ u v

lemma bulkKernelFinite_pairing (n : ℕ) (y₀ a u v u' v' : ℝ) :
    bulkKernelFinite n y₀ a u v u' v' =
      (bulkKernelPairing n y₀ a).pair (bulkWeightedEval n y₀ a u v) (bulkWeightedEval n y₀ a u' v') := by
  unfold bulkKernelFinite bulkWeightedEval
  change _ = ⟪_ • _, Ring.inverse (bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) a) (_ • _)⟫_ℂ
  rw [map_smul, inner_smul_left,inner_smul_right]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

lemma bulkWeightedEval_uniform (n : ℕ) (y₀ a u v L : ℝ) (h : |u| ≤ L) :
    ‖bulkWeightedEval n y₀ a u v‖ ≤ 3*Real.exp ((|a|+√2)*L) := by
  unfold bulkWeightedEval bulkFactor
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (bulkFiniteEval_uniform n y₀ u v) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  gcongr
  have he : -a*u ≤ |a| * |u| := by calc
    -a*u ≤ |(-a) * u| := le_abs_self _
    _ = _ := by rw [abs_mul,abs_neg]
  have hN := div_nonneg (sq_nonneg u) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (bulkN_pos n).le)
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ |a|+√2 by positivity)
  nlinarith

theorem bulkKernelDet_uniform (n k : ℕ) (y₀ a L : ℝ) (f : Fin k → ℝ × ℝ)
    (h : ∀ i, |(f i).1| ≤ L) :
    ‖(Matrix.of (fun i j => bulkKernelFinite n y₀ a (f i).1 (f i).2 (f j).1 (f j).2)).det‖ ≤
      ((bulkPositiveBound a 2)⁻¹*(3*Real.exp ((|a|+√2)*L))^2)^k := by
  let z := fun i => bulkWeightedEval n y₀ a (f i).1 (f i).2
  let Q := bulkKernelPairing n y₀ a
  let C := 3*Real.exp ((|a|+√2)*L)
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have he : Matrix.of (fun i j => bulkKernelFinite n y₀ a (f i).1 (f i).2 (f j).1 (f j).2) =
      Q.gram z := by
    ext i j
    exact bulkKernelFinite_pairing _ _ _ _ _ _ _
  rw [he]
  refine (bulkGramHadamard Q k z).trans ?_
  change (∏ i, (Q.pair (z i) (z i)).re) ≤ (c⁻¹*C^2)^k
  rw [← show (∏ _i : Fin k, c⁻¹*C^2) = (c⁻¹*C^2)^k from by simp]
  apply Finset.prod_le_prod (fun i _ => Q.diagonal_nonneg (z i))
  intro i _
  have hb := bulkWeightedEval_uniform n y₀ a (f i).1 (f i).2 L (h i)
  change ‖z i‖ ≤ C at hb
  let G := bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) a
  have hG : ∀ x, c * ‖x‖^2 ≤ RCLike.re ⟪x,G x⟫_ℂ := by
    intro x
    apply bulkFiniteGram_coercive _ _ _ _ (by norm_num)
    unfold bulkN
    have hh : 0 ≤ (n:ℝ) := by positivity
    linarith
  have hI := bulkCoercive_inverse_bound G c hc hG (z i)
  change (⟪z i,Ring.inverse G (z i)⟫_ℂ).re ≤ c⁻¹*C^2
  have hr := Complex.re_le_norm ⟪z i,Ring.inverse G (z i)⟫_ℂ
  have hq := norm_inner_le_norm (𝕜 := ℂ) (z i) (Ring.inverse G (z i))
  have hs := mul_le_mul_of_nonneg_left hI (norm_nonneg (z i))
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (inv_nonneg.mpr hc.le)
  nlinarith

#print axioms bulkKernelDet_uniform
end
end GinibreWall
