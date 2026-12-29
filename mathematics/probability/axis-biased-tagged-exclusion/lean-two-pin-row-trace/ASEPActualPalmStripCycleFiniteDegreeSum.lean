import ASEPActualPalmStripCycleDegreeBandwidth
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualDegreeAtMostSum (m:ℕ) {ι:Type*} (D:Finset ι) (F:ι→GlobalCloudL2)
    (h:∀i∈D,actualDegreeAtMost m (F i)):actualDegreeAtMost m ((∑i∈D,F i):GlobalCloudL2):=by
  intro B hB
  change actualPalmL2CoeffEval B (∑i∈D,F i)=0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i hi=>h i hi B hB)

theorem actualStripCyclePairConstantZero (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (m:ℕ) (f g:GlobalCloudL2)
    (hf:actualDegreeAtMost 0 f) (hg:actualDegreeAtMost m g):
    actualStripCyclePair ρ hρ hρ1 f g=0∧actualStripCyclePair ρ hρ hρ1 g f=0:=by
  have hF:=actualPalmGlobalReferenceFiniteDegreeFinite 0 f hf
  have hG:=actualPalmGlobalReferenceFiniteDegreeFinite m g hg
  have h0:=actualPalmGlobalReferenceFiniteDegreeNorm 0 f hf
  simp at h0
  have he:actualGlobalReferenceExchangeEnergy f=0:=h0
  have h1:‖actualStripCyclePair ρ hρ hρ1 f g‖≤0:=by
    have h:=(actualStripCyclePairSector ρ hρ hρ1 f g hF hG).2
    rw [he] at h
    simpa using h
  have h2:‖actualStripCyclePair ρ hρ hρ1 g f‖≤0:=by
    have h:=(actualStripCyclePairSector ρ hρ hρ1 g f hG hF).2
    rw [he] at h
    simpa using h
  exact ⟨norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)),norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _))⟩

theorem actualStripCyclePairFiniteDegreeAddLeft (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (m n:ℕ) (f g u:GlobalCloudL2)
    (hf:actualDegreeAtMost m f) (hg:actualDegreeAtMost m g) (hu:actualDegreeAtMost n u):
    actualStripCyclePair ρ hρ hρ1 (f+g) u=actualStripCyclePair ρ hρ hρ1 f u+actualStripCyclePair ρ hρ hρ1 g u:=by
  have hFG:actualDegreeAtMost m (f+g):=by intro B hB;change f B+g B=0;rw [hf B hB,hg B hB,zero_add]
  have h:=actualStripCyclePairSubLeft ρ hρ hρ1 (f+g) g u (actualPalmGlobalReferenceFiniteDegreeFinite m _ hFG)
    (actualPalmGlobalReferenceFiniteDegreeFinite m g hg) (actualPalmGlobalReferenceFiniteDegreeFinite n u hu)
  rw [add_sub_cancel_right] at h
  linear_combination -h

theorem actualStripCyclePairFiniteDegreeAddRight (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (m n:ℕ) (f g u:GlobalCloudL2)
    (hf:actualDegreeAtMost m f) (hg:actualDegreeAtMost m g) (hu:actualDegreeAtMost n u):
    actualStripCyclePair ρ hρ hρ1 u (f+g)=actualStripCyclePair ρ hρ hρ1 u f+actualStripCyclePair ρ hρ hρ1 u g:=by
  have hFG:actualDegreeAtMost m (f+g):=by intro B hB;change f B+g B=0;rw [hf B hB,hg B hB,zero_add]
  have hF:=actualPalmGlobalReferenceFiniteDegreeFinite m f hf
  have hG:=actualPalmGlobalReferenceFiniteDegreeFinite m g hg
  have hU:=actualPalmGlobalReferenceFiniteDegreeFinite n u hu
  rw [actualStripCyclePairConj ρ hρ hρ1 u (f+g) hU (actualPalmGlobalReferenceFiniteDegreeFinite m _ hFG),
    actualStripCyclePairFiniteDegreeAddLeft ρ hρ hρ1 m n f g u hf hg hu,star_add,
    actualStripCyclePairConj ρ hρ hρ1 u f hU hF,actualStripCyclePairConj ρ hρ hρ1 u g hU hG]
  ring

theorem actualStripCyclePairFiniteDegreeSumLeft (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (m n:ℕ) {ι:Type*} (D:Finset ι)
    (F:ι→GlobalCloudL2) (u:GlobalCloudL2) (hF:∀i∈D,actualDegreeAtMost m (F i)) (hu:actualDegreeAtMost n u):
    actualStripCyclePair ρ hρ hρ1 (∑i∈D,F i) u=∑i∈D,actualStripCyclePair ρ hρ hρ1 (F i) u:=by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (actualStripCyclePairConstantZero ρ hρ hρ1 n 0 u (fun B _=>rfl) hu).1
  | insert i I hi IH =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,actualStripCyclePairFiniteDegreeAddLeft ρ hρ hρ1 m n _ _ _
      (hF i (Finset.mem_insert_self _ _)) (actualDegreeAtMostSum m I F (fun j hj=>hF j (Finset.mem_insert_of_mem hj))) hu,
      IH (fun j hj=>hF j (Finset.mem_insert_of_mem hj))]

theorem actualStripCyclePairFiniteDegreeSumRight (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (m n:ℕ) {ι:Type*} (D:Finset ι)
    (F:ι→GlobalCloudL2) (u:GlobalCloudL2) (hF:∀i∈D,actualDegreeAtMost m (F i)) (hu:actualDegreeAtMost n u):
    actualStripCyclePair ρ hρ hρ1 u (∑i∈D,F i)=∑i∈D,actualStripCyclePair ρ hρ hρ1 u (F i):=by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (actualStripCyclePairConstantZero ρ hρ hρ1 n 0 u (fun B _=>rfl) hu).2
  | insert i I hi IH =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,actualStripCyclePairFiniteDegreeAddRight ρ hρ hρ1 m n _ _ _
      (hF i (Finset.mem_insert_self _ _)) (actualDegreeAtMostSum m I F (fun j hj=>hF j (Finset.mem_insert_of_mem hj))) hu,
      IH (fun j hj=>hF j (Finset.mem_insert_of_mem hj))]

#print axioms actualDegreeAtMostSum
#print axioms actualStripCyclePairConstantZero
#print axioms actualStripCyclePairFiniteDegreeAddLeft
#print axioms actualStripCyclePairFiniteDegreeAddRight
#print axioms actualStripCyclePairFiniteDegreeSumLeft
#print axioms actualStripCyclePairFiniteDegreeSumRight
end
end ASEPTwoPin
