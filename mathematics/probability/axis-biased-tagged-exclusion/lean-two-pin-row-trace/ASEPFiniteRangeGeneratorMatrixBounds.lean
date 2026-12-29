import ASEPFiniteRangeGeneratorRowIncidenceBound
import ASEPActualPalmGeneratorMatrixBounds
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeGeneratorRowWeightedBound {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (k:Site→Site) (hk:∀z∈S,k z≠0) (V:ι→Finset Site) (f:ι→Finset Site→ℂ) (hF:∀i B,¬B⊆V i→f i B=0)
    (R:ℝ) (hR:0≤R) (hf:actualCoefficientRowBound I f R) (B:Finset Site):
    (∑i∈I,‖∑j∈S,(p j:ℂ)*asepFiniteRangeDirectionGenerator ρ (V i) (k j) (f i) B‖)≤
      (20*(B.card:ℝ)+6)*R*(∑j∈S,|p j|):=by
  calc
    _≤∑i∈I,∑j∈S,|p j| *‖asepFiniteRangeDirectionGenerator ρ (V i) (k j) (f i) B‖:=by
      apply Finset.sum_le_sum;intro i _
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using norm_sum_le S (fun j:Site=>(p j:ℂ)*asepFiniteRangeDirectionGenerator ρ (V i) (k j) (f i) B)
    _≤∑j∈S,|p j| *((20*(B.card:ℝ)+6)*R):=by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum;intro j hj
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (asepFiniteRangeDirectionGeneratorRowBound I ρ hρ hρ1 (k j) (hk j hj) V f hF R hR hf B) (abs_nonneg _)
    _=_:=by rw [←Finset.sum_mul];ring

def asepFiniteRangeGeneratorMatrix (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (B C:Finset Site):ℂ:=
  asepFiniteRangeCylinderGenerator ρ S p C (actualCloudDelta C) B

def asepFiniteRangeReflectedMatrix (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (B C:Finset Site):ℂ:=
  asepFiniteRangeCylinderReflectedGenerator ρ S p C (actualCloudDelta C) B

theorem asepFiniteRangeGeneratorMatrixRowBound (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (I:Finset (Finset Site)) (B:Finset Site):
    (∑C∈I,‖asepFiniteRangeGeneratorMatrix ρ S p B C‖)≤(20*(B.card:ℝ)+6)*(∑j∈S,|p j|):=by
  simpa [asepFiniteRangeGeneratorMatrix,asepFiniteRangeCylinderGenerator] using
    asepFiniteRangeGeneratorRowWeightedBound I ρ hρ hρ1 S hS p id hS id actualCloudDelta actualCloudDeltaSupport 1 (by norm_num) (actualCloudDeltaRowBound I) B

theorem asepFiniteRangeReflectedMatrixRowBound (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (I:Finset (Finset Site)) (B:Finset Site):
    (∑C∈I,‖asepFiniteRangeReflectedMatrix ρ S p B C‖)≤(20*(B.card:ℝ)+6)*(∑j∈S,|p j|):=by
  simpa [asepFiniteRangeReflectedMatrix,asepFiniteRangeCylinderReflectedGenerator] using
    asepFiniteRangeGeneratorRowWeightedBound I ρ hρ hρ1 S hS p (fun z=>-z) (fun z hz=>neg_ne_zero.mpr (hS z hz)) id actualCloudDelta actualCloudDeltaSupport 1 (by norm_num) (actualCloudDeltaRowBound I) B

theorem asepFiniteRangeGeneratorMatrixAdjoint (ρ:ℝ) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (B C:Finset Site):
    asepFiniteRangeGeneratorMatrix ρ S p B C=star (asepFiniteRangeReflectedMatrix ρ S p C B):=by
  have h:=asepFiniteRangeCylinderGeneratorAdjoint ρ S hS p B C (actualCloudDelta B) (actualCloudDelta C)
    (actualCloudDeltaSupport B) (actualCloudDeltaSupport C)
  rw [actualCylinderCoefficientInnerDeltaLeft,actualCylinderCoefficientInnerDeltaRight] at h
  exact h

theorem asepFiniteRangeGeneratorMatrixColumnBound (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (I:Finset (Finset Site)) (C:Finset Site):
    (∑B∈I,‖asepFiniteRangeGeneratorMatrix ρ S p B C‖)≤(20*(C.card:ℝ)+6)*(∑j∈S,|p j|):=by
  simp_rw [asepFiniteRangeGeneratorMatrixAdjoint ρ S hS p,norm_star]
  exact asepFiniteRangeReflectedMatrixRowBound ρ hρ hρ1 S hS p I C

#print axioms asepFiniteRangeGeneratorMatrixRowBound
#print axioms asepFiniteRangeGeneratorMatrixAdjoint
#print axioms asepFiniteRangeGeneratorMatrixColumnBound
end
end ASEPTwoPin
