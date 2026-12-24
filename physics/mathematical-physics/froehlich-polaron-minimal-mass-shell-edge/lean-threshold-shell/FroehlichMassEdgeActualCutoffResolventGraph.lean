/-
Coercive common-form-domain convergence for the actual cutoff resolvent
test vectors. The same right-hand side is used at every cutoff. The
residual is (e+b)(Ψ-XΛ); no approximating same-momentum eigenstate is
assumed. The number-sector map belongs to the stated graph norm input.
-/
import FroehlichMassEdgeActualUncutScalarLimit

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

noncomputable section
namespace FroehlichMassEdge

section Forms
variable {Q : Type*} [NormedAddCommGroup Q]

theorem actual_resolvent_common_form_difference
    (a : Q → Q → ℂ) (aΛ : ℕ → Q → Q → ℂ)
    (u : Q) (uΛ : ℕ → Q) (rhs : Q → ℂ) (c : ℝ) (hc : 0 < c)
    (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hSub : ∀ n x y z, aΛ n (x-y) z = aΛ n x z-aΛ n y z)
    (hCoer : ∀ n v, c*‖v‖^2 ≤ (aΛ n v v).re)
    (hForm : ∀ n x y, ‖aΛ n x y-a x y‖ ≤ η n*‖x‖*‖y‖)
    (hΛ : ∀ n v, aΛ n (uΛ n) v = rhs v) (hu : ∀ v, a u v = rhs v)
    (n : ℕ) : ‖uΛ n-u‖ ≤ η n*‖u‖/c := by
  let v := uΛ n-u
  have hEq : aΛ n v v = a u v-aΛ n u v := by
    dsimp only [v]
    rw [hSub,hΛ,hu]
  have hB : c*‖v‖^2 ≤ η n*‖u‖*‖v‖ := by
    calc
      _ ≤ (aΛ n v v).re := hCoer n v
      _ = (a u v-aΛ n u v).re := congrArg Complex.re hEq
      _ ≤ ‖a u v-aΛ n u v‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ _ := by rw [norm_sub_rev]; exact hForm n u v
  change ‖v‖ ≤ η n*‖u‖/c
  by_cases hv : v = 0
  · rw [hv,norm_zero]
    exact div_nonneg (mul_nonneg (hη n) (norm_nonneg _)) hc.le
  · apply (le_div_iff₀ hc).2
    exact (mul_le_mul_iff_of_pos_right (norm_pos_iff.2 hv)).1
      (by nlinarith only [hB])

theorem actual_resolvent_common_form_convergence
    (a : Q → Q → ℂ) (aΛ : ℕ → Q → Q → ℂ)
    (u : Q) (uΛ : ℕ → Q) (rhs : Q → ℂ) (c : ℝ) (hc : 0 < c)
    (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) (hη0 : Tendsto η atTop (𝓝 0))
    (hSub : ∀ n x y z, aΛ n (x-y) z = aΛ n x z-aΛ n y z)
    (hCoer : ∀ n v, c*‖v‖^2 ≤ (aΛ n v v).re)
    (hForm : ∀ n x y, ‖aΛ n x y-a x y‖ ≤ η n*‖x‖*‖y‖)
    (hΛ : ∀ n v, aΛ n (uΛ n) v = rhs v) (hu : ∀ v, a u v = rhs v) :
    Tendsto uΛ atTop (𝓝 u) := by
  have h := actual_resolvent_common_form_difference a aΛ u uΛ rhs c hc η hη hSub
    hCoer hForm hΛ hu
  have hNum : Tendsto (fun n => η n*‖u‖) atTop (𝓝 0) := by
    have hc' : Tendsto (fun _ : ℕ => ‖u‖) atTop (𝓝 ‖u‖) := tendsto_const_nhds
    simpa only [zero_mul] using hη0.mul hc'
  have hBound : Tendsto (fun n => η n*‖u‖/c) atTop (𝓝 0) := by
    have hc' : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
    simpa only [zero_div] using hNum.div hc' hc.ne'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  exact ((tendsto_order.1 hBound).2 ε hε).mono fun n hn =>
    by simpa only [dist_eq_norm] using (h n).trans_lt hn

end Forms

section PhysicalResidual
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
variable {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def cutoffResolventResidual (e b : ℝ) (u x : Q) : Q := ((e+b : ℝ) : ℂ) • (u-x)

theorem actual_cutoff_annihilation_residual_to_zero
    (ρ : ℝ) (ann : Q →L[ℂ] Lp H 2 (residualVolume ρ))
    (e b : ℝ) (u : Q) (uΛ : ℕ → Q) (h : Tendsto uΛ atTop (𝓝 u)) :
    Tendsto (fun n => ann (cutoffResolventResidual e b u (uΛ n))) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => u) atTop (𝓝 u) := tendsto_const_nhds
  have hd : Tendsto (fun n => u-uΛ n) atTop (𝓝 (0:Q)) := by
    simpa only [sub_self] using hc.sub h
  have he : Tendsto (fun n => cutoffResolventResidual e b u (uΛ n)) atTop (𝓝 (0:Q)) := by
    simpa only [cutoffResolventResidual,smul_zero] using hd.const_smul (((e+b : ℝ) : ℂ))
  simpa only [map_zero] using (ann.continuous.tendsto (0:Q)).comp he

/-- The original scalar limit fed by the common graph-norm cutoff
resolvent sequence. The explicit cutoff CCR row is an external input. -/
theorem actual_uncut_pull_through_from_form_graph
    (α : ℝ) (P : Momentum) (e b ρ : ℝ) (E : Momentum → ℝ)
    (ψ : Momentum → H) (EΛ : ℕ → Momentum → ℝ) (ψΛ : ℕ → Momentum → H)
    (incl : Q →L[ℂ] H) (ann : Q →L[ℂ] Lp H 2 (residualVolume ρ))
    (u : Q) (uΛ : ℕ → Q) (A : Momentum → H)
    (hRep : (ann u : Momentum → H) =ᵐ[residualVolume ρ] A)
    (hU : Tendsto uΛ atTop (𝓝 u))
    (hE : ∀ᵐ q ∂residualVolume ρ, Tendsto (fun n => EΛ n q) atTop (𝓝 (E q)))
    (hψ : ∀ᵐ q ∂residualVolume ρ, Tendsto (fun n => ψΛ n q) atTop (𝓝 (ψ q)))
    (hCut : ∀ n : ℕ, ∀ᵐ q ∂residualVolume ρ,
      ((EΛ n q+1-e : ℝ) : ℂ)*⟪ψΛ n q,ann (uΛ n) q⟫_ℂ =
        ⟪ψΛ n q,ann (cutoffResolventResidual e b u (uΛ n)) q⟫_ℂ -
          ((physicalCutoff α n (P-q) : ℝ) : ℂ)*⟪ψΛ n q,incl (uΛ n)⟫_ℂ) :
    ScalarPullThrough α P E e ρ ψ A (incl u) := by
  exact actual_uncut_scalar_pull_through_from_cutoff_residual α P e ρ E ψ (incl u)
    EΛ ψΛ (fun n => incl (uΛ n)) (fun n => ann (uΛ n))
    (fun n => ann (cutoffResolventResidual e b u (uΛ n))) (ann u) A hRep
    ((ann.continuous.tendsto u).comp hU)
    (actual_cutoff_annihilation_residual_to_zero ρ ann e b u uΛ hU)
    ((incl.continuous.tendsto u).comp hU) hE hψ hCut

end PhysicalResidual
end FroehlichMassEdge

#print axioms FroehlichMassEdge.actual_resolvent_common_form_convergence
#print axioms FroehlichMassEdge.actual_uncut_pull_through_from_form_graph
