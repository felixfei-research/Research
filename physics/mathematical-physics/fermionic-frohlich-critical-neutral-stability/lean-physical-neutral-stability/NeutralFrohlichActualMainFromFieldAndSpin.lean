import NeutralFrohlichActualIntegratedShiftedForm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Close the actual short-field estimate with the previously native
conditional all-spin partition/Lieb–Thirring theorem. The configuration
probability is the actual norm-squared density, not a separately chosen
measure. The standard kinetic LT and normalized probe cutoff/cap
estimates and their physical marginal identities remain inputs. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E]

def stateDensity (ψ : Ω → E) (X : Ω) : ℝ≥0 := ⟨‖ψ X‖^2, sq_nonneg _⟩
def stateMeasure (μ : Measure Ω) (ψ : Ω → E) : Measure Ω :=
  μ.withDensity (fun X => (stateDensity ψ X : ℝ≥0∞))

theorem stateMeasure_finite (μ : Measure Ω) (ψ : Ω → E)
    (hMass : Integrable (fun X => ‖ψ X‖^2) μ) : IsFiniteMeasure (stateMeasure μ ψ) := by
  unfold stateMeasure
  apply isFiniteMeasure_withDensity
  rw [lintegral_coe_eq_integral (stateDensity ψ) hMass]
  exact ENNReal.ofReal_ne_top

theorem stateMeasure_real_univ (μ : Measure Ω) (ψ : Ω → E)
    (hMass : Integrable (fun X => ‖ψ X‖^2) μ)
    (hNorm : (∫ X, ‖ψ X‖^2 ∂μ)=1) : (stateMeasure μ ψ).real univ = 1 := by
  unfold stateMeasure Measure.real
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_coe_eq_integral]
  · change (ENNReal.ofReal (∫ X, ‖ψ X‖^2 ∂μ)).toReal = 1
    rw [hNorm]
    norm_num
  · exact hMass

theorem stateMeasure_integral (μ : Measure Ω) (ψ : Ω → E)
    (hm : Measurable (stateDensity ψ)) (f : Ω → ℝ) :
    (∫ X, f X ∂stateMeasure μ ψ) = ∫ X, f X*‖ψ X‖^2 ∂μ := by
  unfold stateMeasure
  rw [integral_withDensity_eq_integral_smul hm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun X => by
    change ‖ψ X‖^2*f X = f X*‖ψ X‖^2
    ring

theorem stateMeasure_integrable (μ : Measure Ω) (ψ : Ω → E)
    (hm : Measurable (stateDensity ψ)) (f : Ω → ℝ)
    (hf : Integrable (fun X => f X*‖ψ X‖^2) μ) :
    Integrable f (stateMeasure μ ψ) := by
  unfold stateMeasure
  apply (integrable_withDensity_iff_integrable_smul hm).mpr
  exact hf.congr (Filter.Eventually.of_forall fun X => by
    change f X*‖ψ X‖^2 = ‖ψ X‖^2*f X
    ring)

variable {Y ι A : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedSpace ℝ E] [CompleteSpace E] [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [MeasurableSpace A]

/-- Physical conditional spin-fibre data. Each scalar normalized estimate
has only the cutoff, kinetic LT and cap moment as analytical inputs.
The finite label mask average and Hardy bound are derived by the
previous native package. -/
structure ActualProbeData (μ : Measure Ω) (νx : Measure Y) (x : Ω → ι → Y)
    (T : ι → ℝ) (K C Ccap bStar : ℝ) (q : ℕ) where
  ν : Mask ι → Measure A
  mass : Mask ι → A → ℝ
  Tf : Mask ι → A → ℝ
  near : Mask ι → A → ℝ
  anchor : Mask ι → A → ℝ
  ρ : Mask ι → A → Y → ℝ
  W : Mask ι → A → Y → ℝ
  hP : ∀ σ : Mask ι, Integrable (fun X => probePenalty (reciprocalSquareWeights (x X)) σ) μ
  hA : ∀ σ : Mask ι, Integrable (fun X => anchorPenalty (reciprocalSquareWeights (x X)) σ) μ
  hFull : Integrable (fun X => totalPenalty (reciprocalSquareWeights (x X))) μ
  hITf : ∀ σ, Integrable (fun a => mass σ a * Tf σ a) (ν σ)
  hINf : ∀ σ, Integrable (fun a => mass σ a * near σ a) (ν σ)
  hIAf : ∀ σ, Integrable (fun a => mass σ a * anchor σ a) (ν σ)
  hProbes : ∀ σ, (∫ a, mass σ a * near σ a ∂(ν σ)) =
      ∫ X, probePenalty (reciprocalSquareWeights (x X)) σ ∂μ
  hAnchors : ∀ σ, (∫ a, mass σ a * anchor σ a ∂(ν σ)) =
      ∫ X, anchorPenalty (reciprocalSquareWeights (x X)) σ ∂μ
  hKinetic : ∀ σ, (∫ a, mass σ a * Tf σ a ∂(ν σ)) = probeKinetic T σ
  hFibre : ∀ b : ℝ, 0 < b → b ≤ bStar → ∀ σ : Mask ι,
      ∀ᵐ a ∂(ν σ), 0 ≤ mass σ a ∧ (0 < mass σ a →
        NormalizedProbeCut νx (ρ σ a) (W σ a) K (q : ℝ) C Ccap b
          (Tf σ a) (near σ a) (anchor σ a))

/-- Relative physical neutral main theorem on the form core for at least
two labels. The actual shifted short-field bound (4.4) is derived, as
is the spin Hardy estimate (5.1) and final N-uniform absorption. The
exact cancellation/weak commutator identities, (3.1) scaling, CCR and
conditional probe inputs are still stated, not replaced by a claimed
construction of the ultraviolet-free Hamiltonian. -/
theorem actual_neutral_main_from_short_frames_and_probe_data
    (ν : Measure Y) (μ : Measure Ω) (x : Ω → ι → Y)
    (c0 α Ch Cr Cs C K Cprobe Ccap bStar : ℝ) (q : ℕ)
    (hc0 : 0 < c0) (hα : 0 < α) (hCh : 0 ≤ Ch) (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs)
    (hC1 : 16*Ch ≤ C) (hC2 : 4*Cr+Cs ≤ C) (hcap0 : C*c0 ≤ 1/4)
    (hK : 0 < K) (hq : 0 < q) (hCp : 0 ≤ Cprobe) (hCcap : 0 ≤ Ccap) (hbStar : 0 < bStar)
    (F : ∀ X, ActualShortFieldFrame (E := E) ν (x X) c0 α Ch Cr)
    (hColl : ∀ᵐ X ∂μ, Function.Injective (x X))
    (hm : Measurable (stateDensity (fun X => (F X).ψ)))
    (hMass : Integrable (fun X => ‖(F X).ψ‖^2) μ)
    (hNorm : (∫ X, ‖(F X).ψ‖^2 ∂μ) = 1)
    (hTi : ∀ i, Integrable (fun X => ∑ l, ‖(F X).p i l‖^2) μ)
    (hG : Integrable (fun X => shiftedNumber ν (F X).g) μ)
    (hR : Integrable (fun X => frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2) μ)
    (hIc : Integrable (fun X => commutatorCost ν (√α) (F X).p (F X).h (F X).g (F X).bd) μ)
    (hIr : Integrable (fun X => residualCost ν (√α) (F X).ψ (F X).r (F X).g) μ)
    (D : ActualProbeData (A := A) (stateMeasure μ (fun X => (F X).ψ)) ν x
      (fun i => ∫ X, ∑ l, ‖(F X).p i l‖^2 ∂μ) K Cprobe Ccap bStar q)
    (H Comm Res scalar : ℝ)
    (hComm : |Comm| ≤ ∫ X, commutatorCost ν (√α) (F X).p (F X).h (F X).g (F X).bd ∂μ)
    (hRes : |Res| ≤ ∫ X, residualCost ν (√α) (F X).ψ (F X).r (F X).g ∂μ)
    (hScalar : |scalar| ≤ Cs*α*(∫ X, frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2 ∂μ))
    (hExact : H = (∫ X, localKinetic (F X).p ∂μ)+
      (∫ X, shiftedNumber ν (F X).g ∂μ)-Comm+Res+scalar) :
    (1/2:ℝ)*(∫ X, localKinetic (F X).p ∂μ)-
      neutralSpinStabilityConstant K Cprobe Ccap bStar C c0 q*
      (α+α^2)*(Fintype.card ι:ℝ) ≤ H := by
  let P := stateMeasure μ (fun X => (F X).ψ)
  let T : ι → ℝ := fun i => ∫ X, ∑ l, ‖(F X).p i l‖^2 ∂μ
  have hT : Integrable (fun X => localKinetic (F X).p) μ :=
    integrable_finset_sum _ fun i _ => hTi i
  have hTeq : (∫ X, localKinetic (F X).p ∂μ) = ∑ i, T i := by
    simp only [localKinetic, T]
    exact integral_finset_sum _ fun i _ => hTi i
  haveI : IsFiniteMeasure P := stateMeasure_finite μ _ hMass
  have hPnorm : P.real univ = 1 := stateMeasure_real_univ μ _ hMass hNorm
  have hPcoll : ∀ᵐ X ∂P, Function.Injective (x X) :=
    (withDensity_absolutelyContinuous μ _).ae_le hColl
  have hPIR : Integrable (fun X => frameRadiusCost (x X) c0 α) P :=
    stateMeasure_integrable μ _ hm _ hR
  have hR_eq : (∫ X, frameRadiusCost (x X) c0 α ∂P) =
      ∫ X, frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2 ∂μ :=
    stateMeasure_integral μ _ hm _
  have hs := neutral_shifted_bound_from_actual_short_frames ν μ x c0 α Ch Cr Cs C
    hc0 hα hCh hCr hCs hC1 hC2 hcap0 F hColl hMass hNorm hT hG hR hIc hIr
    H Comm Res scalar hComm hRes hScalar hExact
  rw [hTeq, ← hR_eq] at hs
  have hC : 0 ≤ C := by linarith
  have hGnonneg : 0 ≤ ∫ X, shiftedNumber ν (F X).g ∂μ :=
    integral_nonneg fun X => integral_nonneg fun y => sq_nonneg _
  rw [hTeq]
  exact neutral_form_main_lower_bound_from_fibre_estimates P x T D.ν ν
    D.mass D.Tf D.near D.anchor D.ρ D.W K Cprobe Ccap bStar C c0 α H
    (∫ X, shiftedNumber ν (F X).g ∂μ) q hPnorm hK hq hCp hCcap hbStar hC hc0 hα
    hGnonneg hPcoll D.hP D.hA D.hFull hPIR D.hITf D.hINf D.hIAf
    D.hProbes D.hAnchors D.hKinetic D.hFibre hs

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.stateMeasure_finite
#print axioms NeutralFrohlichGram.stateMeasure_real_univ
#print axioms NeutralFrohlichGram.stateMeasure_integral
#print axioms NeutralFrohlichGram.stateMeasure_integrable
#print axioms NeutralFrohlichGram.actual_neutral_main_from_short_frames_and_probe_data

