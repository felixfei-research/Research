import ASEPActualPalmGeneratorRowIncidenceBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmGeneratorRowWeightedBound {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (p:Fin 4→ℝ) (k:Fin 4→TaggedShiftKind) (V:ι→Finset Site) (f:ι→Finset Site→ℂ) (hF:∀i B,¬B⊆V i→f i B=0)
    (R:ℝ) (hR:0≤R) (hf:actualCoefficientRowBound I f R) (B:Finset Site):
    (∑i∈I,‖∑j:Fin 4,(p j:ℂ)*actualPalmDirectionGenerator ρ (V i) (k j) (f i) B‖)≤
      (20*(B.card:ℝ)+6)*R*(∑j:Fin 4,|p j|):=by
  calc
    _≤∑i∈I,∑j:Fin 4,|p j| *‖actualPalmDirectionGenerator ρ (V i) (k j) (f i) B‖:=by
      apply Finset.sum_le_sum;intro i _
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j:Fin 4=>(p j:ℂ)*actualPalmDirectionGenerator ρ (V i) (k j) (f i) B)
    _≤∑j:Fin 4,|p j| *((20*(B.card:ℝ)+6)*R):=by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum;intro j _
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (actualPalmDirectionGeneratorRowBound I ρ hρ hρ1 (k j) V f hF R hR hf B) (abs_nonneg _)
    _=_:=by rw [←Finset.sum_mul];ring

def actualCloudDelta (C:Finset Site) (B:Finset Site):ℂ:=if B=C then 1 else 0

theorem actualCloudDeltaSupport (C:Finset Site):∀B,¬B⊆C→actualCloudDelta C B=0:=by
  intro B h
  unfold actualCloudDelta
  by_cases he:B=C
  · subst B;exact (h Finset.Subset.rfl).elim
  · simp [he]

theorem actualCloudDeltaRowBound (I:Finset (Finset Site)):
    actualCoefficientRowBound I actualCloudDelta 1:=by
  intro B
  unfold actualCloudDelta
  by_cases h:B∈I
  · rw [Finset.sum_eq_single B]
    · simp
    · intro C _ hC;simp [Ne.symm hC]
    · exact fun h'=> (h' h).elim
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro C hC
      have h':B≠C:=fun he=>h (he ▸ hC)
      simp [h']

def actualPalmGeneratorMatrix (ρ:ℝ) (p:Fin 4→ℝ) (B C:Finset Site):ℂ:=
  actualPalmCylinderGenerator ρ p C (actualCloudDelta C) B

def actualPalmReflectedMatrix (ρ:ℝ) (p:Fin 4→ℝ) (B C:Finset Site):ℂ:=
  actualPalmCylinderReflectedGenerator ρ p C (actualCloudDelta C) B

theorem actualPalmGeneratorMatrixRowBound (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (I:Finset (Finset Site)) (B:Finset Site):
    (∑C∈I,‖actualPalmGeneratorMatrix ρ p B C‖)≤(20*(B.card:ℝ)+6)*(∑j:Fin 4,|p j|):=by
  simpa [actualPalmGeneratorMatrix,actualPalmCylinderGenerator] using
    actualPalmGeneratorRowWeightedBound I ρ hρ hρ1 p actualNearestTagKind id actualCloudDelta actualCloudDeltaSupport 1 (by norm_num) (actualCloudDeltaRowBound I) B

theorem actualPalmReflectedMatrixRowBound (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (I:Finset (Finset Site)) (B:Finset Site):
    (∑C∈I,‖actualPalmReflectedMatrix ρ p B C‖)≤(20*(B.card:ℝ)+6)*(∑j:Fin 4,|p j|):=by
  simpa [actualPalmReflectedMatrix,actualPalmCylinderReflectedGenerator] using
    actualPalmGeneratorRowWeightedBound I ρ hρ hρ1 p (actualPalmReverseTagKind∘actualNearestTagKind) id actualCloudDelta actualCloudDeltaSupport 1 (by norm_num) (actualCloudDeltaRowBound I) B

theorem actualCylinderCoefficientInnerDeltaLeft (B:Finset Site) (v:Finset Site→ℂ):
    actualCylinderCoefficientInner (actualCloudDelta B) v=v B:=by
  unfold actualCylinderCoefficientInner actualCloudDelta
  have he (C:Finset Site):star (if C=B then (1:ℂ) else 0)*v C=if C=B then v B else 0:=by
    split_ifs with h <;> simp [h]
  simp_rw [he]
  exact tsum_ite_eq _ _

theorem actualCylinderCoefficientInnerDeltaRight (C:Finset Site) (u:Finset Site→ℂ):
    actualCylinderCoefficientInner u (actualCloudDelta C)=star (u C):=by
  unfold actualCylinderCoefficientInner actualCloudDelta
  have he (B:Finset Site):star (u B)*(if B=C then (1:ℂ) else 0)=if B=C then star (u C) else 0:=by
    split_ifs with h <;> simp [h]
  simp_rw [he]
  exact tsum_ite_eq _ _

theorem actualPalmGeneratorMatrixAdjoint (ρ:ℝ) (p:Fin 4→ℝ) (B C:Finset Site):
    actualPalmGeneratorMatrix ρ p B C=star (actualPalmReflectedMatrix ρ p C B):=by
  have h:=actualPalmCylinderGeneratorAdjoint ρ p B C (actualCloudDelta B) (actualCloudDelta C)
    (actualCloudDeltaSupport B) (actualCloudDeltaSupport C)
  rw [actualCylinderCoefficientInnerDeltaLeft,actualCylinderCoefficientInnerDeltaRight] at h
  exact h

theorem actualPalmGeneratorMatrixColumnBound (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (I:Finset (Finset Site)) (C:Finset Site):
    (∑B∈I,‖actualPalmGeneratorMatrix ρ p B C‖)≤(20*(C.card:ℝ)+6)*(∑j:Fin 4,|p j|):=by
  simp_rw [actualPalmGeneratorMatrixAdjoint,norm_star]
  exact actualPalmReflectedMatrixRowBound ρ hρ hρ1 p I C

#print axioms actualPalmGeneratorMatrixRowBound
#print axioms actualPalmGeneratorMatrixAdjoint
#print axioms actualPalmGeneratorMatrixColumnBound
end
end ASEPTwoPin
