import BoseAnalyticMeasurable

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace BoseTransfer
open Classical

def pathEnvelopeDomain (A B C : ℝ) : Set ComplexBondParam :=
  {z | A < z.1.re ∧ z.2.1.re < B ∧ ‖z.2.2‖ < Real.sqrt C}

theorem pathEnvelopeDomain_open (A B C : ℝ) : IsOpen (pathEnvelopeDomain A B C) := by
  unfold pathEnvelopeDomain
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    ((isOpen_lt (Complex.continuous_re.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))

theorem physical_parameter_in_envelope (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) :
    let A := β*U/2
    let B := β*μ+1
    let C := (Real.sqrt (β*J)+1)^2
    0 < A ∧ 0 ≤ C ∧ physicalComplexParameter β U μ J ∈ pathEnvelopeDomain A B C := by
  simp only [physicalComplexParameter,pathEnvelopeDomain,mem_setOf_eq,Complex.ofReal_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg (β*J))]
  have hh := mul_pos hβ hU
  have hs := Real.sqrt_nonneg (β*J)
  rw [Real.sqrt_sq (by linarith : 0 ≤ Real.sqrt (β*J)+1)]
  exact ⟨by linarith,sq_nonneg _,by linarith,by linarith,by linarith⟩

def complexUncutHistoryKernel (z : ComplexBondParam) (a b : BondHistory) : ℂ :=
  limUnder atTop (fun Q => complexCutoffHistoryKernel Q z a b)

lemma exists_cutoff_limit_of_envelope (f : ℕ → ℂ) (g : ℕ → ℝ) (l : ℝ)
    (hg : Tendsto g atTop (𝓝 l))
    (hb : ∀ m n, m ≤ n → ‖f n-f m‖ ≤ g n-g m) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
      ∀ n, ‖limUnder atTop f-f n‖ ≤ l-g n := by
  have hC : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hg) _ (half_pos hε))
    refine ⟨N,?_⟩
    have H (m n : ℕ) (hm : N ≤ m) (hn : N ≤ n) (h : m ≤ n) : dist (f n) (f m) < ε := by
      rw [dist_eq_norm]
      have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hN m hm)).1
      have h2 := (abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)).2
      exact (hb m n h).trans_lt (by linarith)
    intro m hm n hn
    rcases le_total m n with h|h
    · exact (dist_comm (f m) (f n)).trans_lt (H m n hm hn h)
    · exact H n m hn hm h
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hC
  have hl : Tendsto f atTop (𝓝 (limUnder atTop f)) := tendsto_nhds_limUnder ⟨y,hy⟩
  refine ⟨hl,fun n => ?_⟩
  exact le_of_tendsto_of_tendsto ((hl.sub tendsto_const_nhds).norm)
    (hg.sub tendsto_const_nhds) ((eventually_ge_atTop n).mono fun i hi => hb n i hi)

theorem actual_complex_uncut_ae_uniform_envelope {A B C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    ∀ᵐ a : BondHistory × BondHistory ∂historyProduct,
      ∀ z ∈ pathEnvelopeDomain A B C,
        Tendsto (fun Q => complexCutoffHistoryKernel Q z a.1 a.2) atTop
          (𝓝 (complexUncutHistoryKernel z a.1 a.2)) ∧
        (∀ n, ‖complexUncutHistoryKernel z a.1 a.2-complexCutoffHistoryKernel n z a.1 a.2‖ ≤
          realHistoryKernel 1 A B C a - bondKernel n 1 A B C a.1 a.2) ∧
        ‖complexUncutHistoryKernel z a.1 a.2‖ ≤ realHistoryKernel 1 A B C a := by
  filter_upwards [actual_pair_chronology_ae,
    Measure.quasiMeasurePreserving_fst.ae actual_history_time_bounds_ae,
    Measure.quasiMeasurePreserving_snd.ae actual_history_time_bounds_ae,
    cutoff_real_ae_limit (μ:=B) zero_lt_one hA hC] with a ht h1 h2 hg
  intro z hz
  have horder := joined_ordered_for_good_history _ _ h1 h2 ht
  obtain ⟨hl,hd⟩ := exists_cutoff_limit_of_envelope
    (fun Q => complexCutoffHistoryKernel Q z a.1 a.2)
    (fun Q => bondKernel Q 1 A B C a.1 a.2) (realHistoryKernel 1 A B C a) hg
    (fun Q R h => by
      simp only [complexCutoffHistoryKernel,bondKernel,if_pos ht]
      exact complex_pathKernel_cutoff_envelope h z A B C hz.1.le hz.2.1.le hz.2.2.le _ horder)
  refine ⟨hl,hd,?_⟩
  apply le_of_tendsto_of_tendsto' hl.norm hg
  intro Q
  simp only [complexCutoffHistoryKernel,bondKernel,if_pos ht]
  exact complex_pathKernel_envelope Q z A B C hz.1.le hz.2.1.le hz.2.2.le _ horder

#print axioms actual_complex_uncut_ae_uniform_envelope
end BoseTransfer
