import ASEPActualPalmGlobalSwapReferenceEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualStripLowerPathMass (j:ℕ) (g:GlobalCloudL2):ℝ:=
  actualTrianglePathSwapMass (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1)) (actualDegreeOneStripL (j+1)) g

def actualStripUpperPathMass (j:ℕ) (g:GlobalCloudL2):ℝ:=
  actualTrianglePathSwapMass (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j) (actualDegreeOneStripM j) g

def actualStripPlaquettePathMass (j:ℕ) (g:GlobalCloudL2):ℝ:=
  actualPlaquettePathSwapMass (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1)) (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j) g

def actualStripEndpointPathMass (g:GlobalCloudL2):ℝ:=
  actualTrianglePathSwapMass (actualDegreeOneStripL 0) (actualDegreeOneStripM 0) (actualDegreeOneStripH 0) g

theorem actualGlobalStripFamilyMass (I:Finset ℕ) (a b:ℕ→Site)
    (hi:Function.Injective a) (hn:∀j,neighbor (a j) (b j)) (g:GlobalCloudL2)
    (hE:actualGlobalReferenceExchangeEnergy g≠⊤):
    (∑j∈I,‖actualCloudPermutationLp (Equiv.swap (a j) (b j)) g-g‖^2)≤(actualGlobalReferenceExchangeEnergy g).toReal:=by
  have h:=actualFiniteGlobalSwapMass I a b (fun i _ j _ he=>hi (congrArg Prod.fst he)) (fun j _=>hn j) g
  have H:=ENNReal.toReal_mono hE h
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _=>sq_nonneg _)] at H
  exact H

theorem actualGlobalStripMInjective:Function.Injective actualDegreeOneStripM:=by
  intro i j h
  have h':=(congrArg Prod.fst h)
  simpa [actualDegreeOneStripM] using h'

theorem actualGlobalStripHInjective:Function.Injective actualDegreeOneStripH:=by
  intro i j h
  have h':=(congrArg Prod.fst h)
  simpa [actualDegreeOneStripH] using h'

theorem actualStripLowerMassOverlap (I:Finset ℕ) (g:GlobalCloudL2)
    (hE:actualGlobalReferenceExchangeEnergy g≠⊤):
    ∑j∈I,actualStripLowerPathMass j g≤2*(actualGlobalReferenceExchangeEnergy g).toReal:=by
  unfold actualStripLowerPathMass actualTrianglePathSwapMass
  rw [Finset.sum_add_distrib,two_mul]
  apply add_le_add
  · exact actualGlobalStripFamilyMass I actualDegreeOneStripM (fun j=>actualDegreeOneStripM (j+1))
      actualGlobalStripMInjective (fun j=>by simp [actualDegreeOneStripM,neighbor]) g hE
  · exact actualGlobalStripFamilyMass I (fun j=>actualDegreeOneStripM (j+1)) (fun j=>actualDegreeOneStripL (j+1))
      (fun i j h=>Nat.add_right_cancel (actualGlobalStripMInjective h))
      (fun j=>by simp [actualDegreeOneStripM,actualDegreeOneStripL,neighbor]) g hE

theorem actualStripUpperMassOverlap (I:Finset ℕ) (g:GlobalCloudL2)
    (hE:actualGlobalReferenceExchangeEnergy g≠⊤):
    ∑j∈I,actualStripUpperPathMass j g≤2*(actualGlobalReferenceExchangeEnergy g).toReal:=by
  unfold actualStripUpperPathMass actualTrianglePathSwapMass
  rw [Finset.sum_add_distrib,two_mul]
  apply add_le_add
  · exact actualGlobalStripFamilyMass I (fun j=>actualDegreeOneStripH (j+1)) actualDegreeOneStripH
      (fun i j h=>Nat.add_right_cancel (actualGlobalStripHInjective h))
      (fun j=>by simp [actualDegreeOneStripH,neighbor]) g hE
  · exact actualGlobalStripFamilyMass I actualDegreeOneStripH actualDegreeOneStripM actualGlobalStripHInjective
      (fun j=>by simp [actualDegreeOneStripH,actualDegreeOneStripM,neighbor]) g hE

theorem actualStripPlaquetteMassOverlap (I:Finset ℕ) (g:GlobalCloudL2)
    (hE:actualGlobalReferenceExchangeEnergy g≠⊤):
    ∑j∈I,actualStripPlaquettePathMass j g≤4*(actualGlobalReferenceExchangeEnergy g).toReal:=by
  unfold actualStripPlaquettePathMass actualPlaquettePathSwapMass
  simp only [Finset.sum_add_distrib]
  have h1:=actualGlobalStripFamilyMass I actualDegreeOneStripM (fun j=>actualDegreeOneStripM (j+1))
      actualGlobalStripMInjective (fun j=>by simp [actualDegreeOneStripM,neighbor]) g hE
  have h2:=actualGlobalStripFamilyMass I (fun j=>actualDegreeOneStripM (j+1)) (fun j=>actualDegreeOneStripH (j+1))
      (fun i j h=>Nat.add_right_cancel (actualGlobalStripMInjective h))
      (fun j=>by simp [actualDegreeOneStripM,actualDegreeOneStripH,neighbor]) g hE
  have h3:=actualGlobalStripFamilyMass I (fun j=>actualDegreeOneStripH (j+1)) actualDegreeOneStripH
      (fun i j h=>Nat.add_right_cancel (actualGlobalStripHInjective h))
      (fun j=>by simp [actualDegreeOneStripH,neighbor]) g hE
  have h4:=actualGlobalStripFamilyMass I actualDegreeOneStripH actualDegreeOneStripM actualGlobalStripHInjective
      (fun j=>by simp [actualDegreeOneStripH,actualDegreeOneStripM,neighbor]) g hE
  linarith

theorem actualStripEndpointMassOverlap (g:GlobalCloudL2) (hE:actualGlobalReferenceExchangeEnergy g≠⊤):
    actualStripEndpointPathMass g≤2*(actualGlobalReferenceExchangeEnergy g).toReal:=by
  unfold actualStripEndpointPathMass actualTrianglePathSwapMass
  have h1:=actualGlobalStripFamilyMass ({0}:Finset ℕ) actualDegreeOneStripL actualDegreeOneStripM
    (fun i j h=>by have hh:=congrArg Prod.fst h;simpa [actualDegreeOneStripL] using hh)
    (fun j=>by simp [actualDegreeOneStripL,actualDegreeOneStripM,neighbor]) g hE
  have h2:=actualGlobalStripFamilyMass ({0}:Finset ℕ) actualDegreeOneStripM actualDegreeOneStripH actualGlobalStripMInjective
    (fun j=>by simp [actualDegreeOneStripM,actualDegreeOneStripH,neighbor]) g hE
  simp only [Finset.sum_singleton] at h1 h2
  linarith

#print axioms actualStripLowerMassOverlap
#print axioms actualStripUpperMassOverlap
#print axioms actualStripPlaquetteMassOverlap
#print axioms actualStripEndpointMassOverlap
end
end ASEPTwoPin
