import GinibreBulkGramStrong
import GinibreBulkExponentialSymbol

open MeasureTheory Filter Set Function
open scoped ENNReal Topology Real InnerProductSpace ComplexConjugate

namespace GinibreWall
noncomputable section

def bulkGramDecay (y₀ e a p : ℝ) : ℝ :=
  a - if bulkEnergy y₀ p < e then 2*π*p else 0

lemma bulkGramDecay_lower (y₀ e a p : ℝ) (he : 0 < e) :
    Real.sqrt e ≤ a → a-Real.sqrt e ≤ bulkGramDecay y₀ e a p := by
  intro ha
  unfold bulkGramDecay
  split
  next h =>
    have hb : 2*π*p ≤ Real.sqrt e := by
      unfold bulkEnergy at h
      by_contra hh
      nlinarith [sq_nonneg y₀,Real.sq_sqrt he.le,Real.sqrt_nonneg e]
    linarith
  next => linarith [Real.sqrt_nonneg e]

lemma bulkGramDecay_meas (y₀ e a : ℝ) : Measurable (bulkGramDecay y₀ e a) := by
  unfold bulkGramDecay bulkEnergy
  apply measurable_const.sub
  exact (by fun_prop : Measurable (fun p : ℝ => 2*π*p)).ite
    (measurableSet_lt (by fun_prop) measurable_const) measurable_const

lemma bulkLimitGramTerm_symbol_ae (y₀ e a u : ℝ) (he : 0 < e) (f : BulkL2) :
    bulkFourierL2Unitary (bulkLimitGramTerm y₀ e he a u f) =ᵐ[volume]
      fun p => (Real.exp (-2*bulkGramDecay y₀ e a p*u) : ℝ) * bulkFourierL2Unitary f p := by
  have hT : bulkLimitGramTerm y₀ e he a u f = ((Real.exp (-2*a*u) : ℝ) : ℂ) • bulkLimitTT y₀ e he u f := by
    unfold bulkLimitGramTerm bulkLimitTT
    simp [← IsScalarTower.algebraMap_smul ℂ]
  rw [hT,map_smul]
  filter_upwards [Lp.coeFn_smul ((Real.exp (-2*a*u) : ℝ):ℂ)
      (bulkFourierL2Unitary (bulkLimitTT y₀ e he u f)),bulkLimitTT_band_ae y₀ e he u f] with p hp hq
  rw [hp,Pi.smul_apply,smul_eq_mul,hq]
  unfold bulkGramDecay
  by_cases hx : bulkEnergy y₀ p < e
  · rw [if_pos hx,if_pos hx,←mul_assoc,Complex.ofReal_exp,← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp [hx]

def bulkGramSymbol (y₀ e a p : ℝ) : ℝ := (2*bulkGramDecay y₀ e a p)⁻¹

lemma bulkGramSymbol_bound (y₀ e a : ℝ) (he : 0 < e) (ha : Real.sqrt e < a) (p : ℝ) :
    ‖((2*(a-Real.sqrt e)*bulkGramSymbol y₀ e a p : ℝ) : ℂ)‖ ≤ 1 := by
  have hh := bulkGramDecay_lower y₀ e a p he ha.le
  have hpos : 0 < bulkGramDecay y₀ e a p := by linarith
  have hpa : 0 < a - Real.sqrt e := sub_pos.mpr ha
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold bulkGramSymbol; positivity)]
  rw [bulkGramSymbol,←div_eq_mul_inv,div_le_one (by positivity)]
  linarith

lemma bulkGramSymbol_meas (y₀ e a : ℝ) :
    Measurable (fun p => ((2*(a-Real.sqrt e)*bulkGramSymbol y₀ e a p : ℝ):ℂ)) := by
  unfold bulkGramSymbol
  exact Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul (measurable_const.mul (bulkGramDecay_meas _ _ _)).inv)

def bulkLimitGramSymbolOp (y₀ e a : ℝ) (he : 0 < e) (ha : Real.sqrt e < a) : BulkEnd :=
  let F := bulkFourierL2Unitary
  ((2*(a-Real.sqrt e))⁻¹ : ℝ) • F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bulkLpMul (fun p => ((2*(a-Real.sqrt e)*bulkGramSymbol y₀ e a p : ℝ):ℂ))
      (bulkGramSymbol_meas y₀ e a)
      (bulkGramSymbol_bound y₀ e a he ha)).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

lemma bulkLimitGramSymbolOp_ae (y₀ e a : ℝ) (he : 0 < e) (ha : Real.sqrt e < a) (f : BulkL2) :
    bulkFourierL2Unitary (bulkLimitGramSymbolOp y₀ e a he ha f) =ᵐ[volume]
      fun p => (bulkGramSymbol y₀ e a p : ℂ) * bulkFourierL2Unitary f p := by
  let F := bulkFourierL2Unitary
  let c := 2*(a-Real.sqrt e)
  let s : ℝ → ℂ := fun p => ((c*bulkGramSymbol y₀ e a p : ℝ):ℂ)
  have hs : Measurable s := by
    unfold s c bulkGramSymbol
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_const.mul (bulkGramDecay_meas _ _ _)).inv)
  have h : bulkLimitGramSymbolOp y₀ e a he ha f =
      ((c⁻¹ : ℝ):ℂ) • F.symm (bulkLpMul s hs (bulkGramSymbol_bound y₀ e a he ha) (F f)) := by
    unfold bulkLimitGramSymbolOp
    simp [c,s,F,← IsScalarTower.algebraMap_smul ℂ]
  rw [h,map_smul]
  change ((c⁻¹ : ℝ):ℂ) • F (F.symm _) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  filter_upwards [Lp.coeFn_smul ((c⁻¹ : ℝ):ℂ)
      (bulkLpMul s hs (bulkGramSymbol_bound y₀ e a he ha) (F f)),
    bulkLpMulLM_ae s hs (bulkGramSymbol_bound y₀ e a he ha) (F f)] with p hp hq
  rw [hp,Pi.smul_apply,smul_eq_mul]
  change bulkLpMul s hs (bulkGramSymbol_bound y₀ e a he ha) (F f) p = _ at hq
  rw [hq,← mul_assoc]
  unfold s
  rw [← Complex.ofReal_mul,←mul_assoc,inv_mul_cancel₀ (show c ≠ 0 by unfold c; linarith),one_mul]

theorem bulk_actual_limit_gram_symbol (y₀ e a : ℝ) (he : 0 < e) (ha : Real.sqrt e < a) :
    bulkLimitGram y₀ e he a = bulkLimitGramSymbolOp y₀ e a he ha := by
  apply ContinuousLinearMap.ext
  intro f
  let F := bulkFourierL2Unitary
  apply F.injective
  apply ext_inner_left ℂ
  intro g
  let L := (innerSL ℂ g).comp F.toContinuousLinearEquiv.toContinuousLinearMap
  have hi : IntegrableOn (fun u => bulkLimitGramTerm y₀ e he a u f) (Ioi 0) :=
    (ContinuousLinearMap.apply ℂ BulkL2 f).integrable_comp (bulkLimitGramTerm_integrable _ _ _ _ ha)
  rw [bulkLimitGram,ContinuousLinearMap.integral_apply (bulkLimitGramTerm_integrable _ _ _ _ ha) f]
  change L (∫ u in Ioi 0, bulkLimitGramTerm y₀ e he a u f) =
    ⟪g,F (bulkLimitGramSymbolOp y₀ e a he ha f)⟫_ℂ
  rw [← L.integral_comp_comm hi,L2.inner_def]
  let H := fun p : ℝ => conj (g p) * F f p
  have hH : Integrable H := by
    have hA : MemLp (fun p => conj (g p)) 2 volume :=
      (Lp.memLp g).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
    exact hA.integrable_mul (Lp.memLp (F f))
  let s := fun u p : ℝ => Real.exp (-2*bulkGramDecay y₀ e a p*u)
  let J := fun u p : ℝ => (s u p : ℂ) * H p
  have hJ : Integrable (uncurry J) ((volume.restrict (Ioi 0)).prod volume) := by
    have hm : Measurable (fun z : ℝ × ℝ => s z.1 z.2) := by
      unfold s
      exact Real.continuous_exp.measurable.comp
        ((measurable_const.mul ((bulkGramDecay_meas _ _ _).comp measurable_snd)).mul measurable_fst)
    have hg : IntegrableOn (fun u : ℝ => Real.exp (2*(Real.sqrt e-a)*u)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hdom := hg.mul_prod hH.norm
    refine Integrable.mono hdom ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
      hH.aestronglyMeasurable.comp_snd) ?_
    have hpos : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ u :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => le_of_lt h)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioi (0:ℝ))) (ν := (volume : Measure ℝ))).ae hpos] with z hz
    change ‖(s z.1 z.2 : ℂ) * H z.2‖ ≤ ‖Real.exp (2*(Real.sqrt e-a)*z.1)*‖H z.2‖‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (bulkGramDecay_lower y₀ e a z.2 he ha.le)) hz]
  have houter (u : ℝ) :
      L (bulkLimitGramTerm y₀ e he a u f) = ∫ p : ℝ, J u p := by
    change ⟪g,F (bulkLimitGramTerm y₀ e he a u f)⟫_ℂ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [bulkLimitGramTerm_symbol_ae y₀ e a u he f] with p hp
    change F _ p = _ at hp
    rw [hp]
    simp only [RCLike.inner_apply,J,s,H,F]
    ring
  simp_rw [houter]
  rw [integral_integral_swap hJ]
  apply integral_congr_ae
  filter_upwards [bulkLimitGramSymbolOp_ae y₀ e a he ha f] with p hp
  rw [hp]
  unfold J s
  rw [integral_mul_const]
  have hD : 0 < bulkGramDecay y₀ e a p := by
    linarith [bulkGramDecay_lower y₀ e a p he ha.le]
  have hI := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun u => Real.exp (-2*bulkGramDecay y₀ e a p*u))
  have hR := integral_exp_mul_Ioi (a := -2*bulkGramDecay y₀ e a p) (by linarith) 0
  have hh : (∫ u in Ioi (0:ℝ), ((Real.exp (-2*bulkGramDecay y₀ e a p*u) : ℝ):ℂ)) =
      (bulkGramSymbol y₀ e a p : ℂ) := by
    refine hI.trans ?_
    rw [hR]
    simp [bulkGramSymbol]
  rw [hh]
  simp only [RCLike.inner_apply,H,F]
  ring

#print axioms bulk_actual_limit_gram_symbol

end
end GinibreWall
