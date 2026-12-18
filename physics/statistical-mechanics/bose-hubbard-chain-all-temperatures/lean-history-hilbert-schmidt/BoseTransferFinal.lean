import BosePhysicalHS
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open scoped ENNReal
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1300000

def realHistoryKernel (β U μ J : ℝ) (x : BondHistory × BondHistory) : ℝ :=
  (infiniteBondKernel β U μ J x.1 x.2).toReal

abbrev historyProduct : Measure (BondHistory × BondHistory) := bondMeasure.prod bondMeasure

theorem infiniteKernel_aeMeasurable (β U μ J : ℝ) :
    AEMeasurable (fun x : BondHistory × BondHistory => infiniteBondKernel β U μ J x.1 x.2)
      historyProduct :=
  AEMeasurable.iSup fun Q => (physical_kernel_aemeasurable Q β U μ J).ennreal_ofReal

theorem infiniteKernel_finite_ae {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    ∀ᵐ x : BondHistory × BondHistory ∂historyProduct, infiniteBondKernel β U μ J x.1 x.2 ≠ ∞ := by
  have hh := physical_transfer_hilbert_schmidt (μ:=μ) hβ hU hJ
  have h := ae_lt_top' ((infiniteKernel_aeMeasurable β U μ J).pow_const 2)
    (ne_of_lt (hh.trans_lt ENNReal.ofReal_lt_top))
  filter_upwards [h] with x hx
  intro htop
  simp [htop] at hx

theorem real_kernel_memLp {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    MemLp (realHistoryKernel β U μ J) 2 historyProduct := by
  refine ⟨(infiniteKernel_aeMeasurable β U μ J).ennreal_toReal.aestronglyMeasurable,?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)]
  have e : (fun x : BondHistory × BondHistory => ‖realHistoryKernel β U μ J x‖ₑ ^
      (2:ℝ≥0∞).toReal) =ᵐ[historyProduct]
    (fun x => infiniteBondKernel β U μ J x.1 x.2 ^ (2:ℕ)) := by
    filter_upwards [infiniteKernel_finite_ae (μ:=μ) hβ hU hJ] with x hx
    rw [realHistoryKernel, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
    simp
  rw [lintegral_congr_ae e]
  exact (physical_transfer_hilbert_schmidt (μ:=μ) hβ hU hJ).trans_lt ENNReal.ofReal_lt_top

theorem cutoff_real_ae_limit {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    ∀ᵐ x : BondHistory × BondHistory ∂historyProduct,
      Tendsto (fun Q => bondKernel Q β U μ J x.1 x.2) atTop (𝓝 (realHistoryKernel β U μ J x)) := by
  filter_upwards [infiniteKernel_finite_ae (μ:=μ) hβ hU hJ] with x hx
  have hm : Monotone fun Q => ENNReal.ofReal (bondKernel Q β U μ J x.1 x.2) :=
    fun m n h => ENNReal.ofReal_le_ofReal (bondKernel_monotone β U μ J x.1 x.2 h)
  have ht := (ENNReal.tendsto_toReal hx).comp (tendsto_atTop_iSup hm)
  change Tendsto (fun Q => (ENNReal.ofReal (bondKernel Q β U μ J x.1 x.2)).toReal) atTop
    (𝓝 (realHistoryKernel β U μ J x)) at ht
  exact ht.congr' (Filter.Eventually.of_forall fun Q =>
    ENNReal.toReal_ofReal (bondKernel_nn Q β U μ J x.1 x.2))

/-- Thus the cutoffs converge in the squared norm of the actual history Hilbert space. -/
theorem cutoff_l2_squared_tends_zero {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) :
    Tendsto (fun Q => ∫ x, (bondKernel Q β U μ J x.1 x.2 - realHistoryKernel β U μ J x)^2
      ∂historyProduct) atTop (𝓝 0) := by
  let g := realHistoryKernel β U μ J
  have hgm := (infiniteKernel_aeMeasurable β U μ J).ennreal_toReal
  have hgI : Integrable (fun x => (g x)^2) historyProduct := by
    refine ⟨(hgm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have e : (fun x : BondHistory × BondHistory => ‖g x ^ 2‖ₑ) =ᵐ[historyProduct]
        (fun x => infiniteBondKernel β U μ J x.1 x.2 ^ (2:ℕ)) := by
      filter_upwards [infiniteKernel_finite_ae (μ:=μ) hβ hU hJ] with x hx
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      unfold g realHistoryKernel
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
    rw [lintegral_congr_ae e]
    exact (physical_transfer_hilbert_schmidt (μ:=μ) hβ hU hJ).trans_lt ENNReal.ofReal_lt_top
  have hh (Q : ℕ) : ∀ᵐ x ∂historyProduct, ‖(bondKernel Q β U μ J x.1 x.2 - g x)^2‖ ≤ g x ^ 2 := by
    filter_upwards [infiniteKernel_finite_ae (μ:=μ) hβ hU hJ] with x hx
    have hq : bondKernel Q β U μ J x.1 x.2 ≤ g x := by
      change _ ≤ (infiniteBondKernel β U μ J x.1 x.2).toReal
      rw [← ENNReal.toReal_ofReal (bondKernel_nn Q β U μ J x.1 x.2)]
      exact ENNReal.toReal_mono hx (le_iSup (fun R => ENNReal.ofReal (bondKernel R β U μ J x.1 x.2)) Q)
    have q0 := bondKernel_nn Q β U μ J x.1 x.2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg q0 (show 0 ≤ 2*g x-bondKernel Q β U μ J x.1 x.2 by linarith)]
  have hn (Q : ℕ) := (((physical_kernel_aemeasurable Q β U μ J).sub hgm).pow_const 2).aestronglyMeasurable
  have hd : ∀ᵐ x ∂historyProduct, Tendsto
      (fun Q => (bondKernel Q β U μ J x.1 x.2 - g x)^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [cutoff_real_ae_limit (μ:=μ) hβ hU hJ] with x hx
    have hc : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) := tendsto_const_nhds
    simpa [g] using (hx.sub hc).pow 2
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun x => g x ^ 2) hn hgI hh hd

end BoseTransfer
