import BoseAnalyticCutoffComparison

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace BoseTransfer
open Classical

lemma complex_factor_analyticAt (Q : ℕ) (t : ℝ) (i j : SiteConfig Q) (z : ComplexBondParam) :
    AnalyticAt ℂ (fun y => complexSiteFactor Q y t i j) z := by
  by_cases h : i = j
  · subst j
    simp only [complexSiteFactor,Matrix.diagonal_apply_eq]
    apply AnalyticAt.cexp
    exact analyticAt_const.mul
      ((analyticAt_fst.mul analyticAt_const).sub ((analyticAt_fst.comp analyticAt_snd).mul analyticAt_const))
  · simp only [complexSiteFactor,Matrix.diagonal_apply_ne _ h]
    exact analyticAt_const

lemma complex_ladder_analyticAt (Q : ℕ) (b : Bool) (i j : SiteConfig Q) (z : ComplexBondParam) :
    AnalyticAt ℂ (fun y => complexWeightedLadder Q y b i j) z :=
  (analyticAt_snd.comp analyticAt_snd).mul analyticAt_const

lemma complex_word_analyticAt (Q : ℕ) (t : ℝ) (es : List Event) (i j : SiteConfig Q) (z : ComplexBondParam) :
    AnalyticAt ℂ (fun y => complexHistoryWord Q y t es i j) z := by
  induction es generalizing t i j with
  | nil => exact complex_factor_analyticAt Q (1-t) i j z
  | cons e es ih =>
    simp only [complexHistoryWord,Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ fun k _ => AnalyticAt.mul ?_ (complex_factor_analyticAt Q _ k j z)
    exact Finset.analyticAt_fun_sum _ fun l _ => (ih e.time i l).mul (complex_ladder_analyticAt Q e.up l k z)

theorem complex_cutoff_analyticAt (Q : ℕ) (a b : BondHistory) (z : ComplexBondParam) :
    AnalyticAt ℂ (fun y => complexCutoffHistoryKernel Q y a b) z := by
  by_cases h : Function.Injective (joinTimes a b)
  · simp only [complexCutoffHistoryKernel,if_pos h,Matrix.trace,Matrix.diag]
    exact Finset.analyticAt_fun_sum _ fun i _ => complex_word_analyticAt Q 0 _ i i z
  · simpa only [complexCutoffHistoryKernel,if_neg h] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexBondParam => (0:ℂ)) z)

lemma complex_factor_real_specialization (Q : ℕ) (β U μ J t : ℝ) (i j : SiteConfig Q) :
    complexSiteFactor Q (physicalComplexParameter β U μ J) t i j = (factor Q β U μ t i j : ℂ) := by
  by_cases h : i = j
  · subst j
    simp only [complexSiteFactor,physicalComplexParameter,factor,Matrix.diagonal_apply_eq,Complex.ofReal_exp]
    congr 1
    rw [physical_site_quadratic]
    push_cast
    ring
  · simp [complexSiteFactor,factor,Matrix.diagonal_apply_ne _ h]

lemma complex_word_real_specialization (Q : ℕ) (β U μ J t : ℝ) (es : List Event)
    (i j : SiteConfig Q) :
    complexHistoryWord Q (physicalComplexParameter β U μ J) t es i j =
      (word Q β U μ J t es i j : ℂ) := by
  induction es generalizing t i j with
  | nil => exact complex_factor_real_specialization Q β U μ J (1-t) i j
  | cons e es ih =>
    simp only [complexHistoryWord,word,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
    simp_rw [ih,complex_factor_real_specialization]
    push_cast
    rfl

theorem complex_cutoff_real_specialization (Q : ℕ) (β U μ J : ℝ) (a b : BondHistory) :
    complexCutoffHistoryKernel Q (physicalComplexParameter β U μ J) a b =
      (bondKernel Q β U μ J a b : ℂ) := by
  by_cases h : Function.Injective (joinTimes a b)
  · simp only [complexCutoffHistoryKernel,bondKernel,if_pos h,pathKernel,Matrix.trace,Matrix.diag]
    push_cast
    exact Finset.sum_congr rfl fun i _ => complex_word_real_specialization Q β U μ J 0 _ i i
  · simp [complexCutoffHistoryKernel,bondKernel,h]

theorem joined_ordered_for_good_history (a b : BondHistory)
    (ha : ∀ i, a.2 i ∈ Ioo (0:ℝ) 1) (hb : ∀ j, b.2 j ∈ Ioo (0:ℝ) 1)
    (ht : Function.Injective (joinTimes a b)) :
    ordered (joinEventsOn a b (Tuple.sort (joinTimes a b))) := by
  refine ⟨joined_pairwise a b ht,?_⟩
  intro e he
  rw [joined_membership] at he
  rcases he with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · exact ha i
  · exact hb j

theorem actual_history_time_bounds_ae :
    ∀ᵐ a : BondHistory ∂bondMeasure, ∀ i, a.2 i ∈ Ioo (0:ℝ) 1 := by
  unfold bondMeasure
  rw [Measure.ae_sum_iff]
  intro s
  apply (historyEmbedding s).ae_map_iff.mpr
  filter_upwards [ae_restrict_mem (simplex_measurable s.1 1)] with x hx
  exact hx.2

theorem actual_complex_kernel_cutoff_ae {A B C : ℝ} (z : ComplexBondParam)
    (ha : A ≤ z.1.re) (hb : z.2.1.re ≤ B) (hc : ‖z.2.2‖ ≤ Real.sqrt C) :
    ∀ᵐ a : BondHistory × BondHistory ∂historyProduct,
      ∀ Q R, Q ≤ R →
        ‖complexCutoffHistoryKernel R z a.1 a.2-complexCutoffHistoryKernel Q z a.1 a.2‖ ≤
        bondKernel R 1 A B C a.1 a.2-bondKernel Q 1 A B C a.1 a.2 := by
  filter_upwards [actual_pair_chronology_ae,
    Measure.quasiMeasurePreserving_fst.ae actual_history_time_bounds_ae,
    Measure.quasiMeasurePreserving_snd.ae actual_history_time_bounds_ae] with a ht h1 h2
  intro Q R h
  simp only [complexCutoffHistoryKernel,bondKernel,if_pos ht]
  exact complex_pathKernel_cutoff_envelope h z A B C ha hb hc _ (joined_ordered_for_good_history _ _ h1 h2 ht)

#print axioms complex_cutoff_analyticAt
#print axioms complex_cutoff_real_specialization
#print axioms actual_complex_kernel_cutoff_ae
end BoseTransfer
