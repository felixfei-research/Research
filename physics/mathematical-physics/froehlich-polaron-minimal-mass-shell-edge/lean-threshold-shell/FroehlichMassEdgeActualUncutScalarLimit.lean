/-
Actual scalar DCT-free cutoff passage at the Fröhlich threshold: on the
residual ball choose one common subsequence from the two L² convergence
statements, use countable a.e. cutoff identities, and pass through the
complex inner products. The cutoff vectors need not be eigenvectors at P.
-/
import FroehlichMassEdgeActualScalarPoleEstimate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Continuous

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

noncomputable section
namespace FroehlichMassEdge

def residualVolume (ρ : ℝ) : Measure Momentum :=
  volume.restrict (Metric.ball (0 : Momentum) ρ)

def physicalCutoff (α : ℝ) (Λ : ℕ) (k : Momentum) : ℝ :=
  if ‖k‖ ≤ (Λ : ℝ) then uncutFormFactor α k else 0

private theorem strictMono_nat_to_atTop {k : ℕ → ℕ} (hk : StrictMono k) :
    Tendsto k atTop atTop := by
  have h (n : ℕ) : n ≤ k n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hk (Nat.lt_succ_self n)))
  exact tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun i hi => hi.trans (h i)

private theorem physical_cutoff_eventually_exact (α : ℝ) (k : Momentum)
    {Λ : ℕ → ℕ} (hΛ : Tendsto Λ atTop atTop) :
    ∀ᶠ n in atTop, physicalCutoff α (Λ n) k = uncutFormFactor α k := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖k‖
  refine ((tendsto_atTop.1 hΛ) N).mono fun n hn => ?_
  have hn' : (N : ℝ) ≤ (Λ n : ℝ) := by exact_mod_cast hn
  simp only [physicalCutoff, if_pos (hN.le.trans hn')]

section Hilbert
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem actual_uncut_scalar_pull_through_from_cutoff_residual
    (α : ℝ) (P : Momentum) (e ρ : ℝ)
    (E : Momentum → ℝ) (ψ : Momentum → H) (Φ : H)
    (EΛ : ℕ → Momentum → ℝ) (ψΛ : ℕ → Momentum → H) (XΛ : ℕ → H)
    (AΛ RΛ : ℕ → Lp H 2 (residualVolume ρ)) (AInf : Lp H 2 (residualVolume ρ))
    (A : Momentum → H) (hRep : (AInf : Momentum → H) =ᵐ[residualVolume ρ] A)
    (hA : Tendsto AΛ atTop (𝓝 AInf))
    (hR : Tendsto RΛ atTop (𝓝 (0 : Lp H 2 (residualVolume ρ))))
    (hX : Tendsto XΛ atTop (𝓝 Φ))
    (hE : ∀ᵐ q ∂residualVolume ρ, Tendsto (fun n => EΛ n q) atTop (𝓝 (E q)))
    (hψ : ∀ᵐ q ∂residualVolume ρ, Tendsto (fun n => ψΛ n q) atTop (𝓝 (ψ q)))
    (hCut : ∀ n : ℕ, ∀ᵐ q ∂residualVolume ρ,
      ((EΛ n q+1-e : ℝ) : ℂ)*⟪ψΛ n q,AΛ n q⟫_ℂ =
        ⟪ψΛ n q,RΛ n q⟫_ℂ -
          ((physicalCutoff α n (P-q) : ℝ) : ℂ)*⟪ψΛ n q,XΛ n⟫_ℂ) :
    ScalarPullThrough α P E e ρ ψ A Φ := by
  obtain ⟨i,hi,hAi⟩ := (tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
  have hiT : Tendsto i atTop atTop := strictMono_nat_to_atTop hi
  obtain ⟨j,hj,hRj⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hR.comp hiT)).exists_seq_tendsto_ae
  have hjT : Tendsto j atTop atTop := strictMono_nat_to_atTop hj
  let k := i ∘ j
  have hk : Tendsto k atTop atTop := hiT.comp hjT
  have hZ : ∀ᵐ q ∂residualVolume ρ, (0 : Lp H 2 (residualVolume ρ)) q = 0 := Lp.coeFn_zero H 2 (residualVolume ρ)
  have hCutAll : ∀ᵐ q ∂residualVolume ρ, ∀ n : ℕ,
      ((EΛ n q+1-e : ℝ) : ℂ)*⟪ψΛ n q,AΛ n q⟫_ℂ =
        ⟪ψΛ n q,RΛ n q⟫_ℂ -
          ((physicalCutoff α n (P-q) : ℝ) : ℂ)*⟪ψΛ n q,XΛ n⟫_ℂ :=
    ae_all_iff.2 hCut
  have hOut : ∀ᵐ q ∂residualVolume ρ,
      ((E q+1-e : ℝ) : ℂ)*⟪ψ q,A q⟫_ℂ =
        -((uncutFormFactor α (P-q) : ℝ) : ℂ)*⟪ψ q,Φ⟫_ℂ := by
    filter_upwards [hAi,hRj,hZ,hRep,hE,hψ,hCutAll] with q hqa hqr hqz hqrep hqe hqψ hqCut
    have hAk : Tendsto (fun l => AΛ (k l) q) atTop (𝓝 (A q)) := by
      rw [← hqrep]
      exact hqa.comp hjT
    have hRk : Tendsto (fun l => RΛ (k l) q) atTop (𝓝 (0 : H)) := by
      rw [← hqz]
      exact hqr
    have hVk := hqψ.comp hk
    have hx := hX.comp hk
    have hEK : Tendsto (fun l => EΛ (k l) q+1-e) atTop (𝓝 (E q+1-e)) :=
      ((hqe.comp hk).add tendsto_const_nhds).sub tendsto_const_nhds
    have hGc : Tendsto (fun l => physicalCutoff α (k l) (P-q)) atTop
        (𝓝 (uncutFormFactor α (P-q))) := by
      have hc : Tendsto (fun _ : ℕ => uncutFormFactor α (P-q)) atTop
        (𝓝 (uncutFormFactor α (P-q))) := tendsto_const_nhds
      have he : (fun l : ℕ => physicalCutoff α (k l) (P-q)) =ᶠ[atTop]
          (fun _ : ℕ => uncutFormFactor α (P-q)) := physical_cutoff_eventually_exact α (P-q) hk
      exact hc.congr' he.symm
    have hLeft := hEK.ofReal.mul (hVk.inner hAk)
    have hRight := (hVk.inner hRk).sub (hGc.ofReal.mul (hVk.inner hx))
    have heq := tendsto_nhds_unique_of_eventuallyEq hLeft hRight
      (Eventually.of_forall fun l => hqCut (k l))
    simpa only [inner_zero_right,zero_sub,neg_mul] using heq
  unfold ScalarPullThrough
  have h := (ae_restrict_iff' (μ := volume) (measurableSet_ball :
    MeasurableSet (Metric.ball (0:Momentum) ρ))).1 hOut
  simpa only [Metric.mem_ball,dist_zero_right] using h

end Hilbert
end FroehlichMassEdge

#print axioms FroehlichMassEdge.actual_uncut_scalar_pull_through_from_cutoff_residual
