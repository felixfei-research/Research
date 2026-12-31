import GarrigueColumnProbabilityRestrict
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter Set
namespace GarrigueFull
variable {X ι κ:Type*} [MeasurableSpace X] {μ:Measure X} [Countable ι] [Countable κ]
local notation "L" => Lp ℂ 2 μ

def restrictValue (S:Set X) (hS:MeasurableSet S) (u:L) : L :=
  (MemLp.indicator hS (Lp.memLp u)).toLp (S.indicator (u:X→ℂ))

theorem restrictValue_ae (S:Set X) (hS:MeasurableSet S) (u:L) :
    (restrictValue S hS u:X→ℂ)=ᵐ[μ] S.indicator (u:X→ℂ) := MemLp.coeFn_toLp _

def restrictValueLinear (S:Set X) (hS:MeasurableSet S) : L→ₗ[ℂ] L where
  toFun:=restrictValue S hS
  map_add':=by
    intro u v
    apply Lp.ext
    filter_upwards [restrictValue_ae S hS (u+v),restrictValue_ae S hS u,restrictValue_ae S hS v,
      Lp.coeFn_add (restrictValue S hS u) (restrictValue S hS v),Lp.coeFn_add u v] with x hx hu hv ha hb
    change restrictValue S hS (u+v) x=(restrictValue S hS u+restrictValue S hS v) x
    rw [hx,ha,Pi.add_apply,hu,hv]
    by_cases h:x∈S
    · simp only [indicator_of_mem h]
      exact hb
    · simp [h]
  map_smul':=by
    intro c u
    apply Lp.ext
    filter_upwards [restrictValue_ae S hS (c•u),restrictValue_ae S hS u,Lp.coeFn_smul c (restrictValue S hS u),
      Lp.coeFn_smul c u] with x hx hu ha hb
    change restrictValue S hS (c•u) x=(c•restrictValue S hS u) x
    rw [hx,ha,Pi.smul_apply,hu]
    by_cases h:x∈S <;> simp [h,hb]

theorem restrictValue_norm_square (S:Set X) (hS:MeasurableSet S) (u:L) :
    ‖restrictValue S hS u‖ₑ^(2:ℝ)=∫⁻ x in S,‖u x‖ₑ^(2:ℝ) ∂μ := by
  rw [←lp_square_lintegral,←lintegral_indicator hS]
  apply lintegral_congr_ae
  filter_upwards [restrictValue_ae S hS u] with x hx
  change ‖restrictValue S hS u x‖ₑ^(2:ℝ)=_
  rw [hx]
  by_cases h:x∈S <;> simp [h]

theorem restrictValue_norm_le (S:Set X) (hS:MeasurableSet S) (u:L) :
    ‖restrictValue S hS u‖≤‖u‖ := by
  have h := restrictValue_norm_square S hS u
  have hB : ‖restrictValue S hS u‖ₑ^(2:ℝ)≤‖u‖ₑ^(2:ℝ) := by
    rw [h,←lp_square_lintegral]
    exact lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
  have hR := ENNReal.toReal_mono (by rw [ENNReal.rpow_ofNat]; exact ENNReal.pow_ne_top enorm_ne_top) hB
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simpa only [ENNReal.rpow_ofNat,ENNReal.toReal_pow,toReal_enorm] using hR

def restrictValueCLM (S:Set X) (hS:MeasurableSet S) : L→L[ℂ] L :=
  (restrictValueLinear S hS).mkContinuous 1 (fun u=>by simpa only [one_mul] using restrictValue_norm_le S hS u)

theorem restrictValueCLM_energy (S:Set X) (hS:MeasurableSet S) (u:L) :
    ‖restrictValueCLM S hS u‖^2=∫ x in S,‖u x‖^2 ∂μ := by
  have h := congrArg ENNReal.toReal (restrictValue_norm_square S hS u)
  rw [←integral_toReal ((Lp.memLp u).aestronglyMeasurable.enorm.pow_const _ |>.mono_measure Measure.restrict_le_self)
    (Eventually.of_forall fun x=>by rw [ENNReal.rpow_ofNat]; exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top enorm_ne_top))] at h
  simpa only [ENNReal.rpow_ofNat,ENNReal.toReal_pow,toReal_enorm] using h

theorem columnProbability_equal_of_covariance (a:lp (fun _:ι=>L) 2) (c:lp (fun _:κ=>L) 2)
    (he:ensembleOperator (fun i=>a i)=ensembleOperator (fun j=>c j)) :
    columnProbability a=ᵐ[μ]columnProbability c := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (columnProbability_integrable a) (columnProbability_integrable c)
  intro S hS _
  rw [columnProbability_restrict,columnProbability_restrict]
  obtain ⟨b,bb,_⟩:=exists_hilbertBasis ℂ L
  have h := ensembleOperator_boundedProbe_equal (fun i=>a i) (fun j=>c j)
    (hilbertColumn_summable a) (hilbertColumn_summable c) he (restrictValueCLM S hS) bb
  simpa only [restrictValueCLM_energy] using h

#print axioms restrictValue_norm_square
#print axioms restrictValueCLM_energy
#print axioms columnProbability_equal_of_covariance
end GarrigueFull
