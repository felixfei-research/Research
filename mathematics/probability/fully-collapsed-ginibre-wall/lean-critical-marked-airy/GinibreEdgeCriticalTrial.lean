import GinibreEdgeCriticalDuhamel
import GinibreEdgeCriticalForms

open MeasureTheory Filter Set
open scoped Topology Real InnerProductSpace
namespace GinibreWall
noncomputable section

lemma edgeCritical_norm_sq_sub_bound (x y : BulkL2) (d : ℝ) (hd : ‖x-y‖ ≤ d) :
    |‖x‖^2-‖y‖^2| ≤ d*(2*‖y‖+d) := by
  have h₁ : |‖x‖-‖y‖| ≤ d := (abs_norm_sub_norm_le _ _).trans hd
  have h₂ : ‖x‖ ≤ ‖y‖+d := by linarith [(le_abs_self (‖x‖-‖y‖)).trans h₁]
  have hd₀ : 0 ≤ d := (norm_nonneg _).trans hd
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖+‖y‖)]
  rw [mul_comm (‖x‖+‖y‖)]
  exact mul_le_mul h₁ (by linarith) (by positivity) hd₀

lemma edgeCritical_trial_integrand (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (g : BulkL2) :
    let a := Real.sqrt 2
    let d := a⁻¹ * ‖edgeLower n g-a • g‖
    |Real.exp (-2*a*u-u^2/bulkN n)*‖edgeTranslation n u g‖^2 -
      Real.exp (-2*a*u-u^2/bulkN n)*‖g‖^2| ≤
      2*d*‖g‖*Real.exp (-a*u) + d^2*Real.exp (-u^2/bulkN n) := by
  dsimp only
  let a := Real.sqrt 2
  let d := a⁻¹ * ‖edgeLower n g-a • g‖
  let x := Real.exp (-a*u) • edgeTranslation n u g
  let y := Real.exp (-a*u) • (edgeCriticalPhase u • g)
  have hn (z : BulkL2) : ‖Real.exp (-a*u) • z‖ = Real.exp (-a*u)*‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hphase : ‖edgeCriticalPhase u‖ = 1 := by
    unfold edgeCriticalPhase
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hdy : ‖x-y‖ ≤ d := by
    unfold x y
    rw [← smul_sub,hn]
    exact edgeCritical_translation_duhamel n u hu g
  have hy : ‖y‖ = Real.exp (-a*u)*‖g‖ := by
    rw [show y = Real.exp (-a*u) • (edgeCriticalPhase u • g) by rfl,
      hn,norm_smul,hphase,one_mul]
  have hd : 0 ≤ d := (norm_nonneg _).trans hdy
  have haa : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hgauss : Real.exp (-u^2/bulkN n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (bulkN_pos n).le)
  have he : Real.exp (-2*a*u-u^2/bulkN n) =
      Real.exp (-u^2/bulkN n)*(Real.exp (-a*u))^2 := by
    calc
      _ = Real.exp (-u^2/(bulkN n)+((-a*u)+(-a*u))) := by congr 1; ring
      _ = _ := by rw [Real.exp_add,Real.exp_add]; ring
  have hleft : |Real.exp (-2*a*u-u^2/bulkN n)*‖edgeTranslation n u g‖^2 -
      Real.exp (-2*a*u-u^2/bulkN n)*‖g‖^2| =
      Real.exp (-u^2/bulkN n)*|‖x‖^2-‖y‖^2| := by
    rw [he,show ‖x‖ = Real.exp (-a*u)*‖edgeTranslation n u g‖ by exact hn _,hy]
    symm
    calc
      _ = |Real.exp (-u^2/bulkN n)*((Real.exp (-a*u)*‖edgeTranslation n u g‖)^2 -
          (Real.exp (-a*u)*‖g‖)^2)| := by rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      _ = _ := by congr 1; ring
  change |Real.exp (-2*a*u-u^2/bulkN n)*‖edgeTranslation n u g‖^2 -
      Real.exp (-2*a*u-u^2/bulkN n)*‖g‖^2| ≤ _
  rw [hleft]
  calc
    _ ≤ Real.exp (-u^2/bulkN n)*(d*(2*‖y‖+d)) :=
      mul_le_mul_of_nonneg_left (edgeCritical_norm_sq_sub_bound x y d hdy) (Real.exp_pos _).le
    _ = Real.exp (-u^2/bulkN n)*(2*d*‖g‖*Real.exp (-a*u)) +
        d^2*Real.exp (-u^2/bulkN n) := by rw [hy]; ring
    _ ≤ _ := add_le_add_right
      (mul_le_of_le_one_left (by positivity) hgauss) _
lemma edgeCritical_trial_form_bound (n : ℕ) (g : BulkL2) :
    let a := Real.sqrt 2
    let d := a⁻¹ * ‖edgeLower n g-a • g‖
    |RCLike.re ⟪g,edgeGram n a g⟫_ℂ -
      (∫ u in Ioi 0, Real.exp (-2*a*u-u^2/bulkN n)) * ‖g‖^2| ≤
      (2*d*‖g‖)*a⁻¹ + d^2*(Real.sqrt (Real.pi/(1/bulkN n))/2) := by
  let a := Real.sqrt 2
  let d := a⁻¹ * ‖edgeLower n g-a • g‖
  let f (u : ℝ) := Real.exp (-2*a*u-u^2/bulkN n)*‖edgeTranslation n u g‖^2
  let h (u : ℝ) := Real.exp (-2*a*u-u^2/bulkN n)*‖g‖^2
  let E (u : ℝ) := Real.exp (-a*u)
  let G (u : ℝ) := Real.exp (-u^2/bulkN n)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hN := bulkN_pos n
  have hE : Integrable E μ := integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  have hG' : G = fun u => Real.exp (-(1/(bulkN n))*u^2) := by
    ext u
    dsimp [G]
    congr 1
    ring
  have hG : Integrable G μ := by
    rw [hG']
    exact (integrable_exp_neg_mul_sq (b := 1/(bulkN n)) (by positivity)).integrableOn
  have hhG : Integrable (fun u => G u * ‖g‖^2) μ := hG.mul_const _
  have hh : Integrable h μ := by
    apply Integrable.mono hhG
    · exact (by fun_prop : Continuous h).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by unfold h; positivity),
        abs_of_nonneg (by unfold G; positivity)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold G
      apply Real.exp_le_exp.mpr
      have hu' : 0 < u := hu
      rw [show -2*a*u = -(2*a*u) by ring]
      simpa only [zero_sub, neg_div] using (sub_le_sub_right (neg_nonpos.mpr (by positivity : 0 ≤ 2*a*u)) (u^2/(bulkN n)))
  have hf : Integrable f μ := by
    let A := innerSL ℂ g
    have hA := A.integrable_comp ((ContinuousLinearMap.apply ℂ BulkL2 g).integrable_comp
      (edgeGramTerm_integrable_all n a))
    have hRe := Complex.reCLM.integrable_comp hA
    apply hRe.congr
    filter_upwards [] with u
    change (⟪g,edgeGramTerm n a u g⟫_ℂ).re = f u
    unfold edgeGramTerm
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,← edgeTranslation_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    change ((Real.exp _ : ℂ)*⟪_,_⟫_ℂ).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (Real.exp (-2*a*u-u^2/bulkN n) * ·)
      (norm_sq_eq_re_inner (𝕜 := ℂ) (edgeTranslation n u g)).symm
  have hGint : ∫ u, G u ∂μ = Real.sqrt (Real.pi/(1/bulkN n))/2 := by
    rw [hG']
    exact integral_gaussian_Ioi _
  have hEint : ∫ u, E u ∂μ = a⁻¹ := by
    change ∫ u in Ioi 0, Real.exp (-a*u) = _
    rw [integral_exp_mul_Ioi (a := -a) (by linarith) 0]
    simp
  change |RCLike.re ⟪g,edgeGram n a g⟫_ℂ -
     (∫ u in Ioi 0, Real.exp (-2*a*u-u^2/bulkN n))*‖g‖^2| ≤ _
  rw [edgeGram_qform,← integral_mul_const]
  change |(∫ u, f u ∂μ)-(∫ u, h u ∂μ)| ≤ _
  rw [← integral_sub hf hh]
  calc
    _ ≤ ∫ u, |f u-h u| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ u, (2*d*‖g‖)*E u+d^2*G u ∂μ := by
      apply integral_mono_ae (hf.sub hh).abs ((hE.const_mul _).add (hG.const_mul _))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact edgeCritical_trial_integrand n u (le_of_lt hu) g
    _ = _ := by rw [integral_add (hE.const_mul _) (hG.const_mul _),
                    integral_const_mul,integral_const_mul,hEint,hGint]

#print axioms edgeCritical_trial_form_bound
end
end GinibreWall
