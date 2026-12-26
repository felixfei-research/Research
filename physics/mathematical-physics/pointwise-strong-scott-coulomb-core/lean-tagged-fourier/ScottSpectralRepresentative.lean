import ScottHilbertSynthesis

namespace ScottActual
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

theorem fourierSynthesis_continuous (A:Space→E)(ha:AEStronglyMeasurable A volume)
    (hW:MemLp (weightedAmp A) 2 volume) : Continuous (fourierSynthesis A) := by
  have hA:=amp_integrable A ha hW
  unfold fourierSynthesis
  apply continuous_of_dominated
  · exact fun x=>(phase_amp_integrable A hA x).1
  · exact fun x=>ae_of_all _ (fun k=>by rw [norm_smul,phase_norm,one_mul])
  · exact hA.norm
  · refine ae_of_all _ (fun k=>?_ )
    unfold fourierPhase
    fun_prop

/-- The synthesis itself supplies a continuous squared-density
representative; if it agrees almost everywhere with the physical
tagged density on a cell, every other continuous representative on
that open cell is identical. The almost-everywhere inverse Fourier
identification remains an explicit hypothesis. -/
theorem actual_spectral_density_unique_rep (A:Space→E)(ha:AEStronglyMeasurable A volume)
    (hW:MemLp (weightedAmp A) 2 volume)(G:Space→E)
    (hRep:G=ᵐ[volume.restrict (ball (0:Space) 1)] fourierSynthesis A) :
    let d := fun x=>‖fourierSynthesis A x‖^2
    Continuous d ∧
      d=ᵐ[volume.restrict (ball (0:Space) 1)] (fun x=>‖G x‖^2) ∧
      ∀ d':Space→ℝ, ContinuousOn d' (ball (0:Space) 1) →
        d'=ᵐ[volume.restrict (ball (0:Space) 1)] (fun x=>‖G x‖^2) →
        EqOn d' d (ball (0:Space) 1) := by
  dsimp
  have hC := (fourierSynthesis_continuous A ha hW).norm.pow 2
  have hE : (fun x=>‖fourierSynthesis A x‖^2)=ᵐ[volume.restrict (ball (0:Space) 1)] (fun x=>‖G x‖^2) := by
    filter_upwards [hRep] with x hx
    rw [hx]
  refine ⟨hC,hE,?_⟩
  intro d' hd' he'
  exact Measure.eqOn_open_of_ae_eq (he'.trans hE.symm) isOpen_ball hd' hC.continuousOn

end
end ScottActual
#print axioms ScottActual.fourierSynthesis_continuous
#print axioms ScottActual.actual_spectral_density_unique_rep
