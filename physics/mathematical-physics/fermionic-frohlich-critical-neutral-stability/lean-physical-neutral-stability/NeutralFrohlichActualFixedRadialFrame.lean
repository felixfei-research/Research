import NeutralFrohlichActualFixedRadialCutoff
import NeutralFrohlichActualRadialRadiusDerivative

/-! Construct actual short-field frame and complete scalar cancellation
for the concrete fixed radial cutoff. Only the physical CCR/field input
remains in the frame constructor. The cutoff and all unit scalar/vector
norm and support hypotheses are discharged here. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def fixedRadialShort := unitRadialShort actualUnitCutoff
def fixedRadialLong := unitRadialLong actualUnitCutoff
def fixedRadialH := unitRadialH actualUnitCutoff
def fixedRadialD := unitRadialD actualUnitCutoff

def fixedRadialFrame (x : ι→PhysSpace) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0:0<c0) (hα:0<α)
    (a : ι→Fin 3→ℝ) (ha : ∀ i,(∑ l,(a i l)^2)≤1/16)
    (ψ : E) (g : PhysSpace→E) (hg : MemLp g 2 volume)
    (p bd : ι→Fin 3→E)
    (hCCR : ∀ i l,‖bd i l‖^2=‖actualSmear volume (shortHFrame x c0 α fixedRadialH i l) g‖^2+
      (∫ y,‖shortHFrame x c0 α fixedRadialH i l y‖^2)*‖ψ‖^2) :
    ActualShortFieldFrame (E:=E) volume x c0 α
      (shortHUnitTrace fixedRadialH) (shortRUnitTrace fixedRadialD) := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  exact actual_scaled_short_frame x hx c0 α hc0 hα fixedRadialH fixedRadialD
    (unit_radial_H_exterior_zero _ hright) (unit_radial_D_exterior_zero _ hright)
    (unit_radial_H_measurable _ hχ) (unit_radial_D_measurable _ hχ)
    (unit_radial_H_sq_integrable _ hχ hright hχb)
    (unit_radial_D_sq_integrable _ hχ hright _ hD hDb) a ha ψ g hg p bd hCCR

theorem actual_fixed_radial_scalar_neutral_bound (x : ι→PhysSpace) (hx:Function.Injective x)
    (c0 α : ℝ) (hc0:0<c0) (hα:0<α) :
    let R (i : ι):=localRadius c0 α (nearestSeparation x i)
    let ell (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) fixedRadialLong (x i)
    let shr (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) fixedRadialShort (x i)
    |α*(∑ i,∑ j ∈ Finset.univ.erase i,(dist (x i) (x j))⁻¹)-α*fieldScalar ell shr| ≤
      α * |(∫ y,(fixedRadialLong y)^2)+2*(∫ y,fixedRadialShort y*fixedRadialLong y)| *
        frameRadiusCost x c0 α := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  exact actual_unit_profile_scalar_neutral_bound x hx c0 α hc0 hα fixedRadialLong fixedRadialShort
    (unit_radial_long_measurable _ hχ) (unit_radial_short_measurable _ hχ)
    (actual_unit_radial_long_sq_integrable _ hχ hleft hright hχb _ hD hDb)
    (unit_radial_short_integrable _ hχ hright hχb _ hD hDb)
    (coulombPrefactor*(128+2*cutoffMass⁻¹)) (by unfold coulombPrefactor;positivity)
    (unit_radial_long_bounded _ hleft hχb _ hD hDb)
    (unit_radial_short_exterior_zero _ hright) (unit_radial_split _)

theorem actual_fixed_radial_zero_mean : (∫ x,fixedRadialShort x)=0 :=
  actual_unit_radial_zero_mean _ actual_unit_cutoff_contDiff actual_unit_cutoff_properties.2.2.1

theorem actual_fixed_radial_radius_derivative (l:Fin 3) (R:ℝ) (hR:0<R) (a y:PhysSpace) :
    HasDerivAt (fun r=>scaledShortProfile r r⁻¹ (fixedRadialH l) a y)
      (scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) a y) R :=
  actual_radial_H_radius_derivative _ actual_unit_cutoff_contDiff l R hR a y

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.fixedRadialFrame
#print axioms NeutralFrohlichGram.actual_fixed_radial_scalar_neutral_bound
#print axioms NeutralFrohlichGram.actual_fixed_radial_zero_mean
#print axioms NeutralFrohlichGram.actual_fixed_radial_radius_derivative
