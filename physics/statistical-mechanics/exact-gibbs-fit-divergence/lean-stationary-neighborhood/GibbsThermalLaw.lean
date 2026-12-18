import GibbsStageNeighborhood
open scoped BigOperators ENNReal
open Filter Set MeasureTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ

theorem cut_cyclicEmbedding {n : ℕ} (u : Fin (n+k+1) → Bool) (i : Fin (n+k+1)) :
    cut (k+1) (cyclicEmbedding u i) = cyclicWindow u i := by
  funext j
  apply congrArg u
  simp only [Int.cast_natCast]
  change (ZMod.finEquiv (n+k+1)).symm ((ZMod.finEquiv (n+k+1)) i +
    (j.val : ZMod (n+k+1))) = _
  rw [map_add, RingEquiv.symm_apply_apply]
  have hj : (ZMod.finEquiv (n+k+1)).symm (j.val : ZMod (n+k+1)) = (⟨j.val % (n+k+1), Nat.mod_lt _ (by omega)⟩ : Fin (n+k+1)) := by
    rw [← Int.cast_natCast]
    exact castOffset_nat (n+k+1) j.val
  rw [hj]
  apply Fin.ext
  change (i.val + j.val % (n+k+1)) % (n+k+1) = (i.val+j.val)%(n+k+1)
  exact Nat.add_mod_mod _ _ _

theorem periodicLaw_cylinderMass {n : ℕ} (u : Fin (n+k+1) → Bool) :
    cylinderMass (periodicLaw u) = sampleFlow (cyclicWindow u) := by
  classical
  funext b
  let B : Set Configuration := cut (k+1) ⁻¹' {b}
  have hB : MeasurableSet B := cut_measurable _ (measurableSet_singleton _)
  let H : Configuration → ℝ := B.indicator 1
  have hH : Measurable H := measurable_const.indicator hB
  change (periodicLaw u).real B = _
  rw [← integral_indicator_one hB]
  change (∫ x, H x ∂(periodicLaw u)) = _
  rw [periodicLaw,integral_smul_measure,integral_map (cyclicEmbedding_measurable u).aemeasurable
    hH.aestronglyMeasurable,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  unfold sampleFlow
  rw [div_eq_mul_inv,mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [H,B,Set.indicator,cut_cyclicEmbedding u i]

noncomputable def thermalWeight (f : A) (n : ℕ) (u : Fin (n+k+1) → Bool) : ℝ :=
  Real.exp (-cyclicEnergy f u) / (∑ v : Fin (n+k+1) → Bool, Real.exp (-cyclicEnergy f v))

theorem thermalWeight_nonneg (f : A) (n : ℕ) (u : Fin (n+k+1) → Bool) :
    0 ≤ thermalWeight f n u := div_nonneg (Real.exp_pos _).le (cycZ_pos (cyclicEnergy f (n:=n))).le

theorem thermalWeight_sum (f : A) (n : ℕ) : (∑ u, thermalWeight f n u) = 1 := by
  unfold thermalWeight
  rw [← Finset.sum_div,div_self (cycZ_pos (cyclicEnergy f (n:=n))).ne']

noncomputable def periodicThermalLaw (f : A) (n : ℕ) : Measure Configuration :=
  Measure.sum (fun u : Fin (n+k+1) → Bool =>
    ENNReal.ofReal (thermalWeight f n u) • periodicLaw u)

noncomputable instance (f : A) (n : ℕ) : IsProbabilityMeasure (periodicThermalLaw f n) := by
  constructor
  rw [periodicThermalLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => thermalWeight_nonneg f n u),
    thermalWeight_sum, ENNReal.ofReal_one]

theorem periodicThermalLaw_stationary (f : A) (n : ℕ) :
    MeasurePreserving shift (periodicThermalLaw f n) (periodicThermalLaw f n) := by
  have hs : Measurable shift := measurable_pi_iff.mpr fun j => measurable_pi_apply (j+1)
  refine ⟨hs,?_⟩
  unfold periodicThermalLaw
  rw [Measure.map_sum hs.aemeasurable]
  congr 1
  funext u
  rw [Measure.map_smul,(periodicLaw_stationary u).map_eq]

theorem periodicThermalLaw_cylinderMass (f : A) (n : ℕ) :
    cylinderMass (periodicThermalLaw f n) = periodicGibbsFlow f n := by
  classical
  funext b
  let B : Set Configuration := cut (k+1) ⁻¹' {b}
  have hB : MeasurableSet B := cut_measurable _ (measurableSet_singleton _)
  change (periodicThermalLaw f n).real B = _
  rw [measureReal_def,periodicThermalLaw,Measure.sum_apply _ hB,tsum_fintype]
  simp only [Measure.smul_apply,smul_eq_mul]
  rw [ENNReal.toReal_sum (fun u _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  have hw (u : Fin (n+k+1) → Bool) : (ENNReal.ofReal (thermalWeight f n u)).toReal = thermalWeight f n u :=
    ENNReal.toReal_ofReal (thermalWeight_nonneg f n u)
  simp_rw [ENNReal.toReal_mul,hw]
  change (∑ u, thermalWeight f n u * cylinderMass (periodicLaw u) b) = _
  simp_rw [periodicLaw_cylinderMass,thermalWeight,div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  rfl

#print axioms periodicThermalLaw_cylinderMass
#print axioms periodicThermalLaw_stationary
end GibbsFit.Binary

