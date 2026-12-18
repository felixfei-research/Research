import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Filter Matrix
open scoped Topology BigOperators Matrix.Norms.Elementwise
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem analytic_det {G : ℂ → Matrix I I ℂ} {z₀ : ℂ}
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) z₀) :
    AnalyticAt ℂ (fun z => (G z).det) z₀ := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  exact Finset.analyticAt_fun_prod _ (fun i _ => hG (σ i) i)

theorem analytic_adjugate {G : ℂ → Matrix I I ℂ} {z₀ : ℂ}
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) z₀) :
    ∀ i j, AnalyticAt ℂ (fun z => (G z).adjugate i j) z₀ := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply analytic_det
  intro a b
  by_cases h : a=j
  · subst a
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simpa [Matrix.updateRow_ne h] using hG a b

theorem inverse_meromorphic {G : ℂ → Matrix I I ℂ} {z₀ : ℂ}
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) z₀)
    (hnear : ∃ᶠ z in 𝓝 z₀, (G z).det ≠ 0) :
    MeromorphicAt (fun z => (G z)⁻¹) z₀ := by
  let D := fun z => (G z).det
  have hD := analytic_det hG
  have hnot : analyticOrderAt D z₀ ≠ ⊤ := fun h =>
    hnear (by simpa [D] using (analyticOrderAt_eq_top.mp h))
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hnot
  obtain ⟨g, hg, hgne, hloc⟩ := hD.analyticOrderAt_eq_natCast.mp hm.symm
  let A := fun z => (g z)⁻¹ • (G z).adjugate
  have ha : AnalyticAt ℂ A z₀ := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    exact (hg.fun_inv hgne).mul (analytic_adjugate hG i j)
  apply MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
  refine ⟨-(m:ℤ), A,ha,?_⟩
  have hgall : ∀ᶠ z in 𝓝 z₀, g z≠0 :=
    hg.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hgne)
  filter_upwards [hloc.filter_mono nhdsWithin_le_nhds, hgall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hDloc hgn hz
  have hzz : z-z₀≠0 := sub_ne_zero.mpr hz
  rw [Matrix.inv_def, show (G z).det = (z-z₀)^m*g z from hDloc]
  rw [Ring.inverse_eq_inv,_root_.mul_inv_rev,zpow_neg,zpow_natCast]
  simp only [A,smul_smul]
  rw [mul_comm]

end MZResidue
