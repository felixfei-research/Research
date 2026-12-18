import GinibreBulkEvaluationStrong

open MeasureTheory Filter Set Metric
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real

namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

lemma bulkLimitGram_symbol_inverse_exact (y₀ e a : ℝ) (he : 0 < e) (ha : Real.sqrt e < a)
    (f : BulkL2) :
    Ring.inverse (bulkLimitGram y₀ e he a) f = bulkLimitInverseSymbol y₀ e a he ha.le f := by
  let G := bulkLimitGram y₀ e he a
  let B := bulkLimitInverseSymbol y₀ e a he ha.le
  have hG : G (B f) = f := by
    apply bulkFourierL2Unitary.injective
    apply Lp.ext
    unfold G
    rw [bulk_actual_limit_gram_symbol y₀ e a he ha]
    filter_upwards [bulkLimitGramSymbolOp_ae y₀ e a he ha (B f),
      bulkLimitInverseSymbol_ae y₀ e a he ha.le f] with p h₁ h₂
    rw [h₁]
    change _ * bulkFourierL2Unitary (B f) p = _
    rw [h₂]
    have hp : 0 < bulkGramDecay y₀ e a p :=
      lt_of_lt_of_le (sub_pos.mpr ha) (bulkGramDecay_lower y₀ e a p he ha.le)
    rw [bulkGramSymbol,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity : 2 * bulkGramDecay y₀ e a p ≠ 0),
      Complex.ofReal_one, one_mul]
  have hUL : ∀ g : BulkL2, bulkPositiveBound a e * ‖g‖^2 ≤ RCLike.re ⟪g,G g⟫_ℂ := by
    intro g
    have ht := ((RCLike.reCLM (K := ℂ)).continuous.tendsto _).comp
      (((innerSL ℂ g).continuous.tendsto _).comp (bulk_actual_gram_strong_supercritical y₀ e he a ha g))
    apply ge_of_tendsto ht
    filter_upwards [] with n
    apply bulkFiniteGram_coercive _ _ _ _ he
    unfold bulkN
    have hh : 0 ≤ (n:ℝ) := by positivity
    linarith
  have hu := bulkCoercive_isUnit G _ (Real.exp_pos _) hUL
  change Ring.inverse G f = B f
  calc
    Ring.inverse G f = Ring.inverse G (G (B f)) := congrArg (fun z : BulkL2 => Ring.inverse G z) hG.symm
    _ = B f := by rw [← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel G hu,ContinuousLinearMap.one_apply]

theorem bulk_actual_gram_inverse_symbol_strong (y₀ e a : ℝ) (he : 0 < e) (ha : Real.sqrt e ≤ a)
    (f : BulkL2) :
    Tendsto (fun n => Ring.inverse (bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ e he a) f)
      atTop (𝓝 (bulkLimitInverseSymbol y₀ e a he ha f)) := by
  rcases ha.lt_or_eq with h | rfl
  · rw [← bulkLimitGram_symbol_inverse_exact y₀ e a he h]
    exact bulk_actual_gram_inverse_supercritical y₀ e he a h f
  · exact bulk_actual_gram_inverse_critical y₀ e he f

def bulkFactor (n : ℕ) (a u : ℝ) : ℝ := Real.exp (-a*u-u^2/(2*bulkN n))

def bulkKernelFinite (n : ℕ) (y₀ a u v u' v' : ℝ) : ℂ :=
  ((bulkFactor n a u * bulkFactor n a u' : ℝ):ℂ) *
    ⟪bulkFiniteEval n y₀ u v,
      Ring.inverse (bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) a)
        (bulkFiniteEval n y₀ u' v')⟫_ℂ

theorem bulk_actual_Gram_kernel_strong_evaluations (y₀ a u v u' v' : ℝ) (ha : Real.sqrt 2 ≤ a)
    (E E' : BulkL2) (hE : Tendsto (fun n => bulkFiniteEval n y₀ u v) atTop (𝓝 E))
    (hE' : Tendsto (fun n => bulkFiniteEval n y₀ u' v') atTop (𝓝 E')) :
    Tendsto (fun n => bulkKernelFinite n y₀ a u v u' v') atTop
      (𝓝 (((Real.exp (-a*u)*Real.exp (-a*u') : ℝ):ℂ) *
        ⟪E,bulkLimitInverseSymbol y₀ 2 a (by norm_num) ha E'⟫_ℂ)) := by
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  let T := fun n => bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) a
  let B := bulkLimitInverseSymbol y₀ 2 a (by norm_num) ha
  have hT : ∀ n x, c * ‖x‖^2 ≤ RCLike.re ⟪x,T n x⟫_ℂ := by
    intro n x
    apply bulkFiniteGram_coercive _ _ _ _ (by norm_num)
    unfold bulkN
    have hh : 0 ≤ (n:ℝ) := by positivity
    linarith
  have hfixed : Tendsto (fun n => Ring.inverse (T n) E') atTop (𝓝 (B E')) :=
    bulk_actual_gram_inverse_symbol_strong y₀ 2 a (by norm_num) ha E'
  have hzero : Tendsto (fun n => Ring.inverse (T n) (bulkFiniteEval n y₀ u' v' - E'))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => bulkCoercive_inverse_bound _ _ hc (hT n) _)
    simpa using ((hE'.sub (tendsto_const_nhds (x := E'))).norm.const_mul c⁻¹)
  have hY : Tendsto (fun n => Ring.inverse (T n) (bulkFiniteEval n y₀ u' v')) atTop (𝓝 (B E')) := by
    simpa [map_sub] using hzero.add hfixed
  have hI : Tendsto (fun n : ℕ => (bulkN n)⁻¹) atTop (𝓝 0) := by
    unfold bulkN
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hF (s : ℝ) : Tendsto (fun n => bulkFactor n a s) atTop (𝓝 (Real.exp (-a*s))) := by
    unfold bulkFactor
    simp_rw [show ∀ n : ℕ, s^2/(2*bulkN n) = (s^2/2)*(bulkN n)⁻¹ by intro n; ring]
    simpa using ((tendsto_const_nhds (x := -a*s)).sub (hI.const_mul (s^2/2))).rexp
  exact ((Complex.continuous_ofReal.tendsto _).comp ((hF u).mul (hF u'))).mul (hE.inner hY)

#print axioms bulk_actual_Gram_kernel_strong_evaluations

end
end GinibreWall
