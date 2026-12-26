import LondonActualLiteralCoulombIntegrability
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I J K P:Type*}[Fintype I][DecidableEq I][Fintype J][DecidableEq J][Fintype K][DecidableEq K][Fintype P][DecidableEq P]

def londonSpinfulLiteralEnergy (b:I→E)(V:(J→E)→ℝ)(Ψ:(J→E)→(J→Fin 2)→ℂ):ℝ:=
  ∑σ:J→Fin 2,∫q:J→E,londonLiteralComplexEnergyDensity b V (fun x=>Ψ x σ) q ∂londonManyMeasure μ J

def londonLiteralCorrectedPotential (b:I→E)(χ:K→E→ℝ)(y:P→E)(q:J→E):ℝ:=
  londonLiteralCoulombPotential y q-∑j:J,londonLiteralShell b χ (q j)

/-- The literal corrected IMS density is absolutely integrable for
all actual compact C¹ spin components, including singular Coulomb terms. -/
theorem actual_london_literal_corrected_density_integrable (hDim:Module.finrank ℝ E=3)
    (b:I→E)(χ:K→E→ℝ)(hχ:∀k,ContDiff ℝ 1 (χ k))(y:P→E)(F:(J→E)→ℂ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F):
    Integrable (londonLiteralComplexEnergyDensity b (londonLiteralCorrectedPotential b χ y) F) (londonManyMeasure μ J):=by
  let ν:=londonManyMeasure μ J
  have hK:Integrable (fun q:J→E=>∑i:J,∑j:I,‖londonComplexSiteSlope F q i (b j)‖^2) ν:=
    integrable_finset_sum Finset.univ (fun i _=>integrable_finset_sum Finset.univ (fun j _=>actual_london_complex_kinetic_integrable μ F hF hFS i (b j)))
  have hV:Integrable (fun q:J→E=>londonLiteralCoulombPotential y q*‖F q‖^2) ν:=by
    simpa using (actual_london_complex_coulomb_integrable μ hDim F hF.continuous hFS y (fun _:J=>(0:E))).2.2
  have hS:Integrable (fun q:J→E=>(∑j:J,londonLiteralShell b χ (q j))*‖F q‖^2) ν:=by
    simpa using actual_london_literal_shell_integrable μ b χ hχ F hF.continuous hFS (fun _:J=>(0:E))
  unfold londonLiteralComplexEnergyDensity londonLiteralCorrectedPotential
  simp_rw [sub_mul]
  exact (hK.const_mul (1/2:ℝ)).add (hV.sub hS)

/-- Exact global spinful IMS energy and mass partition on the actual
finite Coulomb Hamiltonian. No local energy or integrability readout
is supplied, and the full original spin sum is preserved. -/
theorem actual_london_spinful_integrated_IMS (hDim:Module.finrank ℝ E=3)
    (b:I→E)(χ:K→E→ℝ)(hχ:∀k,ContDiff ℝ 1 (χ k))(hPart:∀x:E,∑k:K,(χ k x)^2=1)
    (y:P→E)(Ψ:(J→E)→(J→Fin 2)→ℂ)(hΨ:∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))
    (hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ)):
    (∑home:J→K,londonSpinfulMass μ (londonSpinfulLocalized χ home Ψ))=londonSpinfulMass μ Ψ ∧
    (∑home:J→K,londonSpinfulLiteralEnergy μ b (londonLiteralCorrectedPotential b χ y)
      (londonSpinfulLocalized χ home Ψ))=londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) Ψ:=by
  let ν:=londonManyMeasure μ J
  have hc(home:J→K):=(actual_london_localized_compact_core χ home Ψ hχ hΨ hΨS)
  have hM(home:J→K)(σ:J→Fin 2):Integrable (fun q:J→E=>‖londonSpinfulLocalized χ home Ψ q σ‖^2) ν:=
    (((hc home).1 σ).continuous.memLp_of_hasCompactSupport ((hc home).2 σ) : MemLp _ 2 ν).norm.integrable_sq
  have hE(home:J→K)(σ:J→Fin 2):Integrable (londonLiteralComplexEnergyDensity b (londonLiteralCorrectedPotential b χ y)
      (fun x=>londonSpinfulLocalized χ home Ψ x σ)) ν:=
    actual_london_literal_corrected_density_integrable μ hDim b χ hχ y _ ((hc home).1 σ) ((hc home).2 σ)
  constructor
  · unfold londonSpinfulMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro σ _
    rw [←integral_finset_sum Finset.univ (fun home _=>hM home σ)]
    apply integral_congr_ae
    filter_upwards [] with q
    exact actual_ims_localized_norm_partition (fun j k=>χ k (q j)) (fun j=>hPart (q j)) (Ψ q σ)
  · unfold londonSpinfulLiteralEnergy
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro σ _
    rw [←integral_finset_sum Finset.univ (fun home _=>hE home σ)]
    apply integral_congr_ae
    filter_upwards [] with q
    exact actual_london_literal_IMS_pointwise b χ (londonLiteralCoulombPotential y) (fun x=>Ψ x σ) q hPart hχ (hΨ σ)

#print axioms actual_london_literal_corrected_density_integrable
#print axioms actual_london_spinful_integrated_IMS
end
end LondonLower
