import BBMTimeTail
open Set MeasureTheory Filter
open scoped ENNReal
namespace BBMConvergent

theorem kernel_monotone {L : ℝ→ℝ} {d u v : ℝ} (h : u≤v) :
    laplaceKernel L d v≤laplaceKernel L d u := by
  unfold laplaceKernel
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 d) measurableSet_Ioc] with δ hδ
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonpos_left h (neg_nonpos.2 hδ.1.le)))) _

theorem actual_critical_time_integrable {L g : ℝ→ℝ} {X b P d p a A Y D₁ D₂ G₀ : ℝ}
    (H : PotterControl L X b P) (hp : 1<p) (ha : a*(p-1)=1/2)
    (hd : 0<d) (hdX : d*X≤1) (hY : 0≤Y) (hD₁ : 1≤D₁) (hD₂ : 1≤D₂)
    (hLoc : ∀ s∈Ioc 1 (Real.exp Y),0≤g s ∧ g s≤G₀)
    (hLarge : ∀ s>Real.exp Y,
      g s=criticalWall L p a A s ∧
      2≤d*g s ∧ X≤Real.log s ∧ X≤Real.log (Real.exp 1+s) ∧ X≤g s ∧
      Real.log (Real.exp 1+s)≤D₁*Real.log s ∧ Real.log s≤D₂*g s)
    (hTest : (∫⁻ y in Ioi Y,logCriterion L p y)≠⊤) :
    (∫⁻ s in Ioi 1,exponentWeight g (p-1) s*laplaceKernel L d (g s))≠⊤ := by
  let S := Real.exp Y
  have hS : 1≤S := Real.one_le_exp hY
  have hsplit : Ioi (1:ℝ)=Ioc 1 S∪Ioi S := by
    ext s; constructor
    · intro hs
      by_cases h : s≤S
      · exact Or.inl ⟨hs,h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (hs|hs)
      · exact hs.1
      · exact hS.trans_lt hs
  have hdis : Disjoint (Ioc (1:ℝ) S) (Ioi S) := by
    rw [Set.disjoint_left]
    exact fun s hs ht => (not_lt_of_ge hs.2) ht
  let C := ENNReal.ofReal (Real.exp ((p-1)*A)*Real.sqrt 2*(P*D₁^(3*b/2))^((p-1)/p)*(P*D₂^(3*b/2)))*
        (ENNReal.ofReal P*potterEnvelope b)
  have hC : C≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (potterEnvelope_finite H.exponent))
  have h0 : laplaceKernel L d 0≠⊤ := by
    let z := max X (2/d)
    have hz : 2≤d*z := by
      calc
        2 = d*(2/d) := by field_simp
        _ ≤ d*z := mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le
    exact kernel_zero_finite H hd hdX (le_max_left _ _) hz
  rw [hsplit,lintegral_union measurableSet_Ioi hdis]
  apply ENNReal.add_ne_top.2
  constructor
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (Real.exp ((p-1)*G₀))*laplaceKernel L d 0) ?_)
    · rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0) ENNReal.ofReal_ne_top
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 1 S) measurableSet_Ioc] with s hs
    refine mul_le_mul' ?_ (kernel_monotone (hLoc _ hs).1)
    unfold exponentWeight
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos hs.1.le (by norm_num))).trans ?_
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hLoc _ hs).2 (by linarith))
  · let F := fun s : ℝ => ENNReal.ofReal (s⁻¹*(L (Real.log s))^(-1/p))
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (g:=fun s => C*F s) ?_)
    · rw [lintegral_const_mul' _ _ hC, actual_log_time_substitution]
      exact ENNReal.mul_ne_top hC hTest
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi S) measurableSet_Ioi] with s hs
    obtain ⟨ha₁,ha₂,ha₃,ha₄,ha₅,ha₆,ha₇⟩ := hLarge _ hs
    exact criticalWall_density_bound H hp ha (hS.trans hs.le) ha₁ rfl hd hdX ha₂ ha₃ ha₄ ha₅ hD₁ hD₂ ha₆ ha₇

end BBMConvergent
