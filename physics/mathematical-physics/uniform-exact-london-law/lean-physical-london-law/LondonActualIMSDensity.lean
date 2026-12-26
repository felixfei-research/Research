import LondonActualIMSKinetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace LondonLower
noncomputable section
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {I J K:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def imsShellPotential (d:K→I→J→ℝ):ℝ:=(1/2:ℝ)*∑ a,∑ k,∑ j,(d k a j)^2

def imsBaseDensity (u:H) (v:I→K→H) (V:ℝ):ℝ:=
  (1/2:ℝ)*(∑ a,∑ k,‖v a k‖^2)+V*‖u‖^2

def imsCorrectedDensity (χ:I→J→ℝ)(d:K→I→J→ℝ)(u:H)(v:I→K→H)(V:ℝ)(ν:I→J):ℝ:=
  (1/2:ℝ)*(∑ a,∑ k,‖imsProduct χ ν • v a k + imsPartial χ (d k) a ν • u‖^2)+
    (V-imsShellPotential d)*‖imsProduct χ ν • u‖^2

/-- Pointwise many-particle actual kinetic and multiplication form IMS
identity, with the shell charged to each localized density. -/
theorem actual_ims_density_sum (χ:I→J→ℝ)(d:K→I→J→ℝ)
    (hχ:∀a,∑ j,(χ a j)^2=1) (hd:∀k a,∑ j,χ a j*d k a j=0)
    (u:H)(v:I→K→H)(V:ℝ):
    (∑ ν:I→J,imsCorrectedDensity χ d u v V ν)=imsBaseDensity u v V:=by
  have hKin:(∑ ν:I→J,∑ a,∑ k,‖imsProduct χ ν • v a k+imsPartial χ (d k) a ν • u‖^2)=
      ∑ a,∑ k,(‖v a k‖^2+(∑ j,(d k a j)^2)*‖u‖^2):=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact actual_ims_coordinate_kinetic χ (d k) hχ (hd k) a (v a k) u
  have hSplit:(∑ a,∑ k,(‖v a k‖^2+(∑ j,(d k a j)^2)*‖u‖^2))=
      (∑ a,∑ k,‖v a k‖^2)+(∑ a,∑ k,∑ j,(d k a j)^2)*‖u‖^2:=by
    simp only [Finset.sum_add_distrib,←Finset.sum_mul]
  unfold imsCorrectedDensity imsBaseDensity imsShellPotential
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hKin,hSplit,
    actual_ims_localized_norm_partition χ hχ]
  ring

/-- Literal integration of the true pointwise partition on any
configuration measure. Only integrability of the displayed densities
is required, so signed Coulomb potential terms may be included. -/
theorem actual_ims_integrated_form {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (χ:X→I→J→ℝ)(d:X→K→I→J→ℝ)(u:X→H)(v:X→I→K→H)(V:X→ℝ)
    (hχ:∀x a,∑ j,(χ x a j)^2=1)(hd:∀x k a,∑ j,χ x a j*d x k a j=0)
    (hInt:∀ν:I→J,Integrable (fun x=>imsCorrectedDensity (χ x) (d x) (u x) (v x) (V x) ν) μ):
    (∑ν:I→J,∫ x,imsCorrectedDensity (χ x) (d x) (u x) (v x) (V x) ν ∂μ)=
      ∫ x,imsBaseDensity (u x) (v x) (V x) ∂μ:=by
  rw [←integral_finset_sum _ (fun ν _=>hInt ν)]
  apply integral_congr_ae
  filter_upwards [] with x
  exact actual_ims_density_sum (χ x) (d x) (hχ x) (hd x) (u x) (v x) (V x)

#print axioms actual_ims_density_sum
#print axioms actual_ims_integrated_form
end
end LondonLower
