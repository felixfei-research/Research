import BoseAnalyticEnvelopeLimit

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace BoseTransfer
open Classical

theorem actual_complex_uncut_memLp {A B C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (z : ComplexBondParam) (hz : z ∈ pathEnvelopeDomain A B C) :
    MemLp (fun a : BondHistory × BondHistory => complexUncutHistoryKernel z a.1 a.2) 2 historyProduct := by
  have hev := actual_complex_uncut_ae_uniform_envelope (B:=B) hA hC
  have hD : AEMeasurable (fun a : BondHistory × BondHistory => complexUncutHistoryKernel z a.1 a.2)
      historyProduct := aemeasurable_of_tendsto_metrizable_ae'
        (fun Q => (actual_complex_bond_measurable Q z).aemeasurable) (hev.mono fun a h => (h z hz).1)
  apply (real_kernel_memLp (μ:=B) zero_lt_one hA hC).of_le_mul (c:=1) hD.aestronglyMeasurable
  filter_upwards [hev] with a ha
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ realHistoryKernel 1 A B C a from ENNReal.toReal_nonneg)]
  exact (ha z hz).2.2

theorem actual_complex_uniform_cutoff_at_history {A B C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    ∀ᵐ a : BondHistory × BondHistory ∂historyProduct,
      TendstoUniformlyOn (fun Q z => complexCutoffHistoryKernel Q z a.1 a.2)
        (fun z => complexUncutHistoryKernel z a.1 a.2) atTop (pathEnvelopeDomain A B C) := by
  filter_upwards [actual_complex_uncut_ae_uniform_envelope (B:=B) hA hC,
    cutoff_real_ae_limit (μ:=B) zero_lt_one hA hC] with a ha hb
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hn : Tendsto (fun n => realHistoryKernel 1 A B C a-bondKernel n 1 A B C a.1 a.2)
      atTop (𝓝 0) := by
    have ht : Tendsto (fun _ : ℕ => realHistoryKernel 1 A B C a) atTop
      (𝓝 (realHistoryKernel 1 A B C a)) := tendsto_const_nhds
    simpa only [sub_self] using ht.sub hb
  filter_upwards [hn.eventually_lt_const hε] with n hn z hz
  rw [dist_eq_norm]
  exact ((ha z hz).2.1 n).trans_lt hn

theorem complex_uncut_real_specialization_ae (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    (fun a : BondHistory×BondHistory => complexUncutHistoryKernel (physicalComplexParameter β U μ J) a.1 a.2)
    =ᵐ[historyProduct] fun a => (realHistoryKernel β U μ J a : ℂ) := by
  obtain ⟨hA,hC,hz⟩ := physical_parameter_in_envelope β U μ J hβ hU
  filter_upwards [actual_complex_uncut_ae_uniform_envelope hA hC,
    cutoff_real_ae_limit (μ:=μ) hβ hU hJ] with a ha hb
  exact tendsto_nhds_unique ((ha _ hz).1) (by
    simpa only [complex_cutoff_real_specialization] using (Complex.continuous_ofReal.tendsto _).comp hb)

def complexRawSectorCut (w : ℤ) (a : BondHistory×BondHistory) : Prop :=
  a.1 ∈ historySector w ∧ a.2 ∈ historySector w

theorem complexRawSectorCut_measurable (w : ℤ) :
    MeasurableSet {a : BondHistory × BondHistory | complexRawSectorCut w a} :=
  ((historySector_measurable w).preimage measurable_fst).inter
    ((historySector_measurable w).preimage measurable_snd)

def complexUncutSector (w : ℤ) (z : ComplexBondParam) (a : BondHistory×BondHistory) : ℂ :=
  if complexRawSectorCut w a then complexUncutHistoryKernel z a.1 a.2 else 0

def complexCutoffSector (w : ℤ) (Q : ℕ) (z : ComplexBondParam) (a : BondHistory×BondHistory) : ℂ :=
  if complexRawSectorCut w a then complexCutoffHistoryKernel Q z a.1 a.2 else 0

theorem complexUncutSector_memLp {A B C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (w : ℤ) (z : ComplexBondParam) (hz : z ∈ pathEnvelopeDomain A B C) :
    MemLp (complexUncutSector w z) 2 historyProduct := by
  have hm := MemLp.indicator (complexRawSectorCut_measurable w) (actual_complex_uncut_memLp hA hC z hz)
  convert hm using 1

theorem complexCutoffSector_analyticAt (w : ℤ) (Q : ℕ) (a : BondHistory×BondHistory) (z : ComplexBondParam) :
    AnalyticAt ℂ (fun y => complexCutoffSector w Q y a) z := by
  by_cases h : complexRawSectorCut w a
  · simpa only [complexCutoffSector,if_pos h] using complex_cutoff_analyticAt Q a.1 a.2 z
  · simpa only [complexCutoffSector,if_neg h] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexBondParam => (0:ℂ)) z)

theorem complex_sector_physical_specialization_ae (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U)
    (hJ : 0 ≤ J) (w : ℤ) :
    complexUncutSector w (physicalComplexParameter β U μ J) =ᵐ[historyProduct]
      fun a => (blockRealKernel β U μ J w a : ℂ) := by
  filter_upwards [complex_uncut_real_specialization_ae β U μ J hβ hU hJ] with a ha
  unfold complexUncutSector blockRealKernel blockRawKernel complexRawSectorCut
  by_cases h : a.1 ∈ historySector w ∧ a.2 ∈ historySector w
  · rw [if_pos h,if_pos h]
    exact ha
  · simp [h]

#print axioms complexUncutSector_memLp
#print axioms actual_complex_uniform_cutoff_at_history
#print axioms complex_sector_physical_specialization_ae
end BoseTransfer
