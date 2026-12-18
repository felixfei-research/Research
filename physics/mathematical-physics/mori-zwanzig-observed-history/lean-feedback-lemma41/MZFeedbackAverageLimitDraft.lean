import MZFeedbackAverageEnergyDraft

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

theorem feedbackAverage_converges_continuous (q : ℝ → H) (hqc : Continuous q) (t : ℝ) :
    Tendsto (fun h => feedbackAverage h q t) (𝓝[>] (0:ℝ)) (𝓝 (q t)) := by
  simpa [feedbackAverage,add_comm] using
    (continuous_primitive_deriv q hqc t).tendsto_slope_zero_right

theorem feedbackAverage_converges_ae (f : ℝ → E) (hf : LocallyIntegrable f volume) :
    ∀ᵐ t : ℝ ∂volume, Tendsto (fun h => feedbackAverage h f t) (𝓝[>] (0:ℝ)) (𝓝 (f t)) := by
  have hlin (L : E →L[ℝ] ℝ) : ∀ᵐ t : ℝ ∂volume,
      Tendsto (fun h => L (feedbackAverage h f t)) (𝓝[>] (0:ℝ)) (𝓝 (L (f t))) := by
    have hL : LocallyIntegrable (fun t => L (f t)) volume := locallyIntegrable_iff.mpr
      (fun K hK => L.integrable_comp (hf.integrableOn_isCompact hK))
    have hcomm (x : ℝ) : (∫ s in (0:ℝ)..x, L (f s)) = L (primitive f x) := by
      have hfi : IntervalIntegrable f volume 0 x :=
        intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
      rw [L.intervalIntegral_comp_comm hfi]
      rfl
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hL] with t hd
    have he := (hd 0).tendsto_slope_zero_right
    refine he.congr fun h => ?_
    simp only [feedbackAverage,map_smul,map_sub,smul_eq_mul,hcomm]
  let P (i : I) : E →L[ℝ] ℂ := (EuclideanSpace.proj i : E →L[ℂ] ℂ).restrictScalars ℝ
  have hRe := Filter.eventually_all.mpr (fun i : I => hlin (Complex.reCLM.comp (P i)))
  have hIm := Filter.eventually_all.mpr (fun i : I => hlin (Complex.imCLM.comp (P i)))
  filter_upwards [hRe,hIm] with t hr hi
  have hcoord (i : I) :
      Tendsto (fun h => feedbackAverage h f t i) (𝓝[>] (0:ℝ)) (𝓝 (f t i)) := by
    let e := Complex.equivRealProdCLM.toHomeomorph
    have hd : Tendsto (fun h => e (feedbackAverage h f t i)) (𝓝[>] (0:ℝ)) (𝓝 (e (f t i))) :=
      (hr i).prodMk_nhds (hi i)
    simpa only [e.symm_apply_apply] using (e.symm.continuous.continuousAt.tendsto.comp hd)
  let e := PiLp.homeomorph 2 (fun _ : I => ℂ)
  have he : Tendsto (fun h => e (feedbackAverage h f t)) (𝓝[>] (0:ℝ)) (𝓝 (e (f t))) :=
    tendsto_pi_nhds.mpr hcoord
  exact e.isEmbedding.tendsto_nhds_iff.mp he

#print axioms feedbackAverage_converges_ae
end MZResidue
