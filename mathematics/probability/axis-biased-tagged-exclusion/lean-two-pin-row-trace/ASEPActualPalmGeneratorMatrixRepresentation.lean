import ASEPActualPalmGeneratorMatrixBounds
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmGeneratorMatrixRepresentation (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    actualPalmCylinderGenerator ρ p V g B=∑C∈V.powerset,actualPalmGeneratorMatrix ρ p B C*g C:=by
  have h:=actualPalmCylinderGeneratorAdjoint ρ p B V (actualCloudDelta B) g (actualCloudDeltaSupport B) hG
  rw [actualCylinderCoefficientInnerDeltaLeft,actualCylinderCoefficientInnerFiniteRight V _ g hG] at h
  rw [h]
  apply Finset.sum_congr rfl;intro C _
  rw [actualPalmGeneratorMatrixAdjoint]
  rfl

theorem actualPalmGeneratorMatrixRepresentationDegree (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (m:ℕ) (hm:actualDegreeAtMost m g) (B:Finset Site):
    actualPalmCylinderGenerator ρ p V g B=∑C∈V.powerset.filter (fun C=>C.card≤m),actualPalmGeneratorMatrix ρ p B C*g C:=by
  rw [actualPalmGeneratorMatrixRepresentation ρ p V g hG]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro C hC hC'
  have hh:¬C.card≤m:=fun h=>hC' (Finset.mem_filter.mpr ⟨hC,h⟩)
  rw [hm C (by omega),mul_zero]

theorem actualFiniteWeightedRowCauchy {ι:Type*} (I:Finset ι) (a f:ι→ℂ):
    ‖∑i∈I,a i*f i‖^2≤(∑i∈I,‖a i‖)*(∑i∈I,‖a i‖*‖f i‖^2):=by
  have hnorm:‖∑i∈I,a i*f i‖≤∑i∈I,‖a i‖*‖f i‖:=by
    simpa only [norm_mul] using norm_sum_le I (fun i=>a i*f i)
  have hs:∀i,0≤‖a i‖:=fun _=>norm_nonneg _
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq I
    (fun i=>Real.sqrt ‖a i‖) (fun i=>Real.sqrt ‖a i‖*‖f i‖)
  have h1 (i:ι):Real.sqrt ‖a i‖*(Real.sqrt ‖a i‖*‖f i‖)=‖a i‖*‖f i‖:=by
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (hs i)]
  have h2 (i:ι):(Real.sqrt ‖a i‖*‖f i‖)^2=‖a i‖*‖f i‖^2:=by rw [mul_pow,Real.sq_sqrt (hs i)]
  simp_rw [h1,Real.sq_sqrt (norm_nonneg _),h2] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

theorem actualFiniteComplexSchur {ι κ:Type*} (I:Finset ι) (J:Finset κ) (A:ι→κ→ℂ) (f:κ→ℂ)
    (R C:ℝ) (hR:0≤R) (hC:0≤C)
    (hrow:∀i∈I,∑j∈J,‖A i j‖≤R) (hcol:∀j∈J,∑i∈I,‖A i j‖≤C):
    (∑i∈I,‖∑j∈J,A i j*f j‖^2)≤R*C*(∑j∈J,‖f j‖^2):=by
  calc
    _≤∑i∈I,R*(∑j∈J,‖A i j‖*‖f j‖^2):=by
      apply Finset.sum_le_sum;intro i hi
      exact (actualFiniteWeightedRowCauchy J (A i) f).trans (mul_le_mul_of_nonneg_right (hrow i hi) (Finset.sum_nonneg (fun j _=>by positivity)))
    _=R*(∑j∈J,(∑i∈I,‖A i j‖)*‖f j‖^2):=by
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl;intro j _
      rw [Finset.sum_mul]
    _≤R*(∑j∈J,C*‖f j‖^2):=by
      apply mul_le_mul_of_nonneg_left _ hR
      exact Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg _))
    _=_:=by rw [←Finset.mul_sum];ring

#print axioms actualPalmGeneratorMatrixRepresentation
#print axioms actualPalmGeneratorMatrixRepresentationDegree
#print axioms actualFiniteComplexSchur
end
end ASEPTwoPin
