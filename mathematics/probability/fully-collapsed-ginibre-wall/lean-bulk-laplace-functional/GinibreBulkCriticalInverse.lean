import GinibreBulkCriticalSymbol
import GinibreBulkGramInverse

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology Real InnerProductSpace

namespace GinibreWall
noncomputable section

lemma bulkL2_normSq_integral (g : BulkL2) : ‖g‖^2 = ∫ p : ℝ, ‖g p‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def]
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
  apply integral_congr_ae
  filter_upwards [] with p
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (g p)).symm

lemma bulkLimitCutoff_exhaust (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    Tendsto (fun n : ℕ => bulkDefLimitCutoff y₀ (bulkBandThreshold (e-e/((n:ℝ)+2))) f)
      atTop (𝓝 (bulkDefLimitCutoff y₀ (bulkBandThreshold e) f)) := by
  let d := fun n : ℕ => e-e/((n:ℝ)+2)
  let P := bulkDefLimitCutoff y₀ (bulkBandThreshold e)
  let Q := fun n => bulkDefLimitCutoff y₀ (bulkBandThreshold (d n))
  let F := bulkFourierL2Unitary
  have hd (n : ℕ) : 0 < d n ∧ d n < e := by
    have hh : (n:ℝ)+2 > 1 := by
      have hn : 0 ≤ (n:ℝ) := by positivity
      linarith
    have hden : 0 < (n:ℝ)+2 := by positivity
    refine ⟨sub_pos.mpr ?_, sub_lt_self _ (by positivity)⟩
    rw [div_lt_iff₀ hden]
    nlinarith
  have hD : Tendsto d atTop (𝓝 e) := by
    have hi : Tendsto (fun n : ℕ => ((n:ℝ)+2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [d,div_eq_mul_inv] using (tendsto_const_nhds (x := e)).sub (hi.const_mul e)
  let J := fun n p => ({p : ℝ | d n ≤ bulkEnergy y₀ p ∧ bulkEnergy y₀ p < e} : Set ℝ).indicator
    (fun p => ‖F f p‖^2) p
  have hJ (n : ℕ) : MeasurableSet {p : ℝ | d n ≤ bulkEnergy y₀ p ∧ bulkEnergy y₀ p < e} := by
    have hm : Measurable (bulkEnergy y₀) := by unfold bulkEnergy; fun_prop
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp (F f)).aestronglyMeasurable).1 (Lp.memLp (F f))
  have hInt : Tendsto (fun n => ∫ p : ℝ, J n p) atTop (𝓝 0) := by
    have hl (p : ℝ) : Tendsto (fun n => J n p) atTop (𝓝 0) := by
      by_cases hh : bulkEnergy y₀ p < e
      · apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_order.1 hD).1 (bulkEnergy y₀ p) hh] with n hn
        simp [J,not_le.mpr hn]
      · simpa [J,hh] using tendsto_const_nhds (x := (0 : ℝ))
    have hh := tendsto_integral_of_dominated_convergence
      (fun p => ‖F f p‖^2) (F := J) (fun n => (hi.indicator (hJ n)).aestronglyMeasurable)
      hi (fun n => by filter_upwards [] with p; by_cases hp : d n ≤ bulkEnergy y₀ p ∧ bulkEnergy y₀ p < e <;>
        simp [J,hp]) (Eventually.of_forall hl)
    simpa using hh
  have heq (n : ℕ) : ‖Q n f-P f‖^2 = ∫ p : ℝ, J n p := by
    rw [← F.norm_map (Q n f-P f),bulkL2_normSq_integral,map_sub]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F (Q n f)) (F (P f)),
      bulkDefLimitCutoff_ae_e y₀ (d n) (hd n).1 f,bulkDefLimitCutoff_ae_e y₀ e he f] with p hp hq hr
    change F (Q n f) p = _ at hq
    change F (P f) p = _ at hr
    rw [hp,Pi.sub_apply,hq,hr]
    by_cases hd' : bulkEnergy y₀ p < d n
    · have hE := hd'.trans (hd n).2
      simp [J,hd',hE,not_le.mpr hd']
    · by_cases hE : bulkEnergy y₀ p < e <;> simp [J,hd',hE,le_of_not_gt hd',F]
  have hnorm : Tendsto (fun n => ‖Q n f-P f‖) atTop (𝓝 0) := by
    have hh := (Real.continuous_sqrt.tendsto 0).comp hInt
    convert hh using 1
    · funext n
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (heq n))
    · simp
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm

lemma bulkComplement_scalar_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => ∫ u in Ioi (0:ℝ), Real.exp (-2*a*u-u^2/bulkN n)) atTop (𝓝 ((2*a)⁻¹)) := by
  have hi := integrableOn_exp_mul_Ioi (a := -2*a) (by linarith) 0
  have htt : Tendsto (fun n : ℕ => ∫ u in Ioi (0:ℝ), Real.exp (-2*a*u-u^2/bulkN n))
      atTop (𝓝 (∫ u in Ioi (0:ℝ), Real.exp (-2*a*u))) := by
    apply tendsto_integral_of_dominated_convergence (fun u => Real.exp (-2*a*u))
    · intro n
      exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-2*a*u-u^2/bulkN n))).aestronglyMeasurable
    · exact hi
    · intro n
      filter_upwards [] with u
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) (bulkN_pos n).le))
    · filter_upwards [] with u
      have hI : Tendsto (fun n : ℕ => (bulkN n)⁻¹) atTop (𝓝 0) := by
        unfold bulkN
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simp_rw [div_eq_mul_inv]
      simpa using ((tendsto_const_nhds (x := -2*a*u)).sub (hI.const_mul (u^2))).rexp
  have hval : (∫ u in Ioi (0:ℝ), Real.exp (-2*a*u)) = (2*a)⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith) 0]
    simp [div_eq_mul_inv]
  rw [hval] at htt
  exact htt

lemma bulkLimitInverseSymbol_commutes (y₀ e a d : ℝ) (he : 0 < e) (hd : 0 < d)
    (ha : Real.sqrt e ≤ a) (f : BulkL2) :
    bulkDefLimitCutoff y₀ (bulkBandThreshold d) (bulkLimitInverseSymbol y₀ e a he ha f) =
      bulkLimitInverseSymbol y₀ e a he ha (bulkDefLimitCutoff y₀ (bulkBandThreshold d) f) := by
  apply bulkFourierL2Unitary.injective
  apply Lp.ext
  filter_upwards [bulkDefLimitCutoff_ae_e y₀ d hd (bulkLimitInverseSymbol y₀ e a he ha f),
    bulkLimitInverseSymbol_ae y₀ e a he ha (bulkDefLimitCutoff y₀ (bulkBandThreshold d) f),
    bulkLimitInverseSymbol_ae y₀ e a he ha f, bulkDefLimitCutoff_ae_e y₀ d hd f] with p hp hq hr hs
  rw [hp,hq,hr,hs]
  split <;> simp

lemma bulkLimitInverseSymbol_complement (y₀ e a : ℝ) (he : 0 < e) (ha : Real.sqrt e ≤ a) (f : BulkL2) :
    (2*a)⁻¹ • (bulkLimitInverseSymbol y₀ e a he ha f -
      bulkDefLimitCutoff y₀ (bulkBandThreshold e) (bulkLimitInverseSymbol y₀ e a he ha f)) =
      f-bulkDefLimitCutoff y₀ (bulkBandThreshold e) f := by
  apply bulkFourierL2Unitary.injective
  let B := bulkLimitInverseSymbol y₀ e a he ha
  let P := bulkDefLimitCutoff y₀ (bulkBandThreshold e)
  let F := bulkFourierL2Unitary
  have hp : 0 < a := (Real.sqrt_pos.2 he).trans_le ha
  have hcast : (2*a)⁻¹ • (B f - P (B f)) =
      (((2*a)⁻¹ : ℝ):ℂ) • (B f - P (B f)) := by
    rw [← IsScalarTower.algebraMap_smul ℂ]
    rfl
  rw [hcast,map_smul,map_sub,map_sub]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (((2*a)⁻¹ : ℝ):ℂ) (F (B f) - F (P (B f))),
    Lp.coeFn_sub (F (B f)) (F (P (B f))), Lp.coeFn_sub (F f) (F (P f)),
    bulkLimitInverseSymbol_ae y₀ e a he ha f,bulkDefLimitCutoff_ae_e y₀ e he (B f),
    bulkDefLimitCutoff_ae_e y₀ e he f] with p h₁ h₂ h₃ h₄ h₅ h₆
  change F (B f) p = _ at h₄
  change F (P (B f)) p = _ at h₅
  change F (P f) p = _ at h₆
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,Pi.sub_apply,h₃,Pi.sub_apply,h₅,h₄,h₆]
  by_cases h : bulkEnergy y₀ p < e
  · simp [h,F]
  · rw [if_neg h,if_neg h,sub_zero,sub_zero,bulkGramDecay,if_neg h,sub_zero,
      ←mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity : 2*a ≠ 0),
      Complex.ofReal_one,one_mul]

theorem bulk_actual_gram_inverse_critical (y₀ e : ℝ) (he : 0 < e) (f : BulkL2) :
    Tendsto (fun n => Ring.inverse (bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ e he (Real.sqrt e)) f)
      atTop (𝓝 (bulkLimitInverseSymbol y₀ e (Real.sqrt e) he le_rfl f)) := by
  let a := Real.sqrt e
  have ha : 0 < a := Real.sqrt_pos.2 he
  let T := fun n => bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ e he a
  let B := bulkLimitInverseSymbol y₀ e a he (by rfl)
  let P := bulkDefLimitCutoff y₀ (bulkBandThreshold e)
  let Pn := fun n => bulkPN n y₀ (bulkBandThreshold e)
  let c := bulkPositiveBound a e
  have hc : 0 < c := Real.exp_pos _
  have hT : ∀ n x, c * ‖x‖^2 ≤ RCLike.re ⟪x,T n x⟫_ℂ := by
    intro n x
    apply bulkFiniteGram_coercive _ _ _ _ he
    unfold bulkN
    have hh : 0 ≤ (n:ℝ) := by positivity
    linarith
  let S := {z : BulkL2 | ∃ d : ℝ, 0 < d ∧ d < e ∧
    ∃ x : BulkL2, bulkDefLimitCutoff y₀ (bulkBandThreshold d) x + (x-P x) = z}
  have hS : Dense S := by
    intro x
    have ht := (bulkLimitCutoff_exhaust y₀ e he x).add (tendsto_const_nhds (x := x-P x))
    have ht' : Tendsto (fun n : ℕ => bulkDefLimitCutoff y₀ (bulkBandThreshold (e-e/((n:ℝ)+2))) x + (x-P x)) atTop (𝓝 x) := by simpa [P] using ht
    apply mem_closure_of_tendsto ht'
    filter_upwards [] with n
    let d := e-e/((n:ℝ)+2)
    have hden : 0 < (n:ℝ)+2 := by positivity
    have hden' : (n:ℝ)+2 > 1 := by
      have hn : 0 ≤ (n:ℝ) := by positivity
      linarith
    have hh : 0 < d := sub_pos.mpr ((div_lt_iff₀ hden).2 (by nlinarith))
    exact ⟨d,hh,sub_lt_self _ (by positivity),x,rfl⟩
  refine bulk_strong_of_dense_uniform (fun n => Ring.inverse (T n)) B
    (max c⁻¹ (‖B‖+1)) (by positivity)
    (fun n x => (bulkCoercive_inverse_bound (T n) c hc (hT n) x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun x => (B.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (le_trans (by linarith) (le_max_right _ _)) (norm_nonneg _))) S hS ?_ f
  rintro z ⟨d,hd,hde,x,rfl⟩
  let Q := bulkDefLimitCutoff y₀ (bulkBandThreshold d)
  let Qn := fun n => bulkPN n y₀ (bulkBandThreshold d)
  let f1 := Q x + (x-P x)
  let r := B x
  let vn := fun n => Qn n r + (r-Pn n r)
  have hdS : Real.sqrt d < a := Real.sqrt_lt_sqrt hd.le hde
  have hmixed : Real.sqrt e+Real.sqrt d < 2*a := by unfold a at *; linarith
  have hv : Tendsto vn atTop (𝓝 (B f1)) := by
    have hq := bulk_actual_physical_band_projection_limit y₀ d hd r
    have hp := bulk_actual_physical_band_projection_limit y₀ e he r
    have hr := hq.add ((tendsto_const_nhds (x := r)).sub hp)
    have heq : Q r + (r-P r) = B f1 := by
      unfold r f1
      rw [map_add,map_sub]
      change _ + (_-bulkDefLimitCutoff y₀ (bulkBandThreshold e) (bulkLimitInverseSymbol y₀ e a he _ x)) = _
      rw [bulkLimitInverseSymbol_commutes y₀ e a e he he le_rfl]
      unfold Q
      rw [bulkLimitInverseSymbol_commutes y₀ e a d he hd le_rfl]
    simpa [vn,Q,Qn,P,Pn,heq] using hr
  have h1 : Tendsto (fun n => T n (Qn n r)) atTop (𝓝 (Q x)) := by
    let M := fun n => bulkFiniteMixedGram (bulkN n) (bulkN_pos n) y₀ e d he hd a
    let U := bulkLimitMixedGram y₀ e d he hd a
    have hb : ∀ n f, ‖M n f‖ ≤ (2*a-Real.sqrt e-Real.sqrt d)⁻¹ * ‖f‖ := by
      intro n f
      unfold M bulkFiniteMixedGram
      rw [ContinuousLinearMap.integral_apply (bulkFiniteMixedGramTerm_integrable _ _ _ _ _ _ _ _ ) f]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hi := integrableOn_exp_mul_Ioi (a := Real.sqrt e+Real.sqrt d-2*a) (by linarith) 0
      have hj := (ContinuousLinearMap.apply ℂ BulkL2 f).integrable_comp
        (bulkFiniteMixedGramTerm_integrable (bulkN n) (bulkN_pos n) y₀ e d he hd a)
      have hbd : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
          ‖bulkFiniteMixedGramTerm (bulkN n) (bulkN_pos n) y₀ e d he hd a u f‖ ≤
          Real.exp ((Real.sqrt e+Real.sqrt d-2*a)*u) * ‖f‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact ((bulkFiniteMixedGramTerm _ _ _ _ _ _ _ _ _).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right
            ((bulkFiniteMixedGramTerm_norm _ _ _ _ _ _ _ _ _ hu.le).trans
              (Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) (bulkN_pos n).le))))
            (norm_nonneg _))
      refine (integral_mono_ae hj.norm (hi.mul_const _) hbd).trans_eq ?_
      rw [integral_mul_const,integral_exp_mul_Ioi (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      congr 1
      rw [neg_div, one_div, ← inv_neg]
      congr 1
      ring
    have hx := bulk_actual_physical_band_projection_limit y₀ d hd r
    have heq (n : ℕ) : T n (Qn n r) = M n (Qn n r) :=
      bulkFiniteGram_restrict_small _ _ _ _ _ he hd hde.le a r
    have hout : U (Q r) = Q x := by
      unfold U Q
      rw [bulkLimitMixedGram_restrict_small y₀ e d he hd hde.le a hmixed hdS]
      exact bulkLimitInverseSymbol_correct_small y₀ e d a he hd hde.le le_rfl hdS x
    simp_rw [heq]
    rw [← hout]
    have hdiff : Tendsto (fun n => M n (Qn n r - Q r)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hb n _)
      simpa [Q,Qn] using ((hx.sub (tendsto_const_nhds (x := Q r))).norm).const_mul
        ((2*a-Real.sqrt e-Real.sqrt d)⁻¹)
    have hh : Tendsto (fun n => M n (Q r)) atTop (𝓝 (U (Q r))) :=
      bulk_actual_mixed_gram_strong y₀ e d he hd a hmixed (Q r)
    simpa [map_sub] using hdiff.add hh
  have h2 : Tendsto (fun n => T n (r-Pn n r)) atTop (𝓝 (x-P x)) := by
    have hp := bulk_actual_physical_band_projection_limit y₀ e he r
    have hh := (bulkComplement_scalar_limit a ha).smul
      ((tendsto_const_nhds (x := r)).sub hp)
    have heq (n : ℕ) : T n (r-Pn n r) =
        (∫ u in Ioi (0:ℝ), Real.exp (-2*a*u-u^2/bulkN n)) • (r-Pn n r) :=
      bulkFiniteGram_complement _ _ _ _ he a r
    simp_rw [heq]
    rw [← bulkLimitInverseSymbol_complement y₀ e a he le_rfl x]
    exact hh
  have hX : Tendsto (fun n => T n (vn n)) atTop (𝓝 f1) := by
    simpa [vn,f1,map_add] using h1.add h2
  have hE : Tendsto (fun n => Ring.inverse (T n) f1 - vn n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using ((tendsto_const_nhds (x := f1)).sub hX).norm.const_mul c⁻¹)
    have hU := bulkCoercive_isUnit (T n) c hc (hT n)
    have same : Ring.inverse (T n) f1 - vn n = Ring.inverse (T n) (f1-T n (vn n)) := by
      rw [map_sub,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel (T n) hU,
        ContinuousLinearMap.one_apply]
    rw [same]
    exact bulkCoercive_inverse_bound _ _ hc (hT n) _
  change Tendsto (fun n => Ring.inverse (T n) f1) atTop (𝓝 (B f1))
  simpa using hE.add hv

#print axioms bulk_actual_gram_inverse_critical

end
end GinibreWall
