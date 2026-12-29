import ASEPActualPalmStripCycleEnergyOverlap
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualFiniteCycleSectorSum {ι:Type*} (I:Finset ι) (F:ι→ℂ) (M N:ι→ℝ) (K A B:ℝ)
    (hK:0≤K) (hM:∀i∈I,0≤M i) (hN:∀i∈I,0≤N i)
    (hF:∀i∈I,‖F i‖≤K*Real.sqrt (M i)*Real.sqrt (N i))
    (hA:∑i∈I,M i≤A) (hB:∑i∈I,N i≤B):
    ∑i∈I,‖F i‖≤K*Real.sqrt A*Real.sqrt B:=by
  have h1:∑i∈I,‖F i‖≤∑i∈I,K*(Real.sqrt (M i)*Real.sqrt (N i)):=by
    apply Finset.sum_le_sum;intro i hi;simpa [mul_assoc] using hF i hi
  rw [←Finset.mul_sum] at h1
  have hcs:=Real.sum_mul_le_sqrt_mul_sqrt I (fun i=>Real.sqrt (M i)) (fun i=>Real.sqrt (N i))
  have hsm:∑i∈I,(Real.sqrt (M i))^2=∑i∈I,M i:=Finset.sum_congr rfl fun i hi=>Real.sq_sqrt (hM i hi)
  have hsn:∑i∈I,(Real.sqrt (N i))^2=∑i∈I,N i:=Finset.sum_congr rfl fun i hi=>Real.sq_sqrt (hN i hi)
  rw [hsm,hsn] at hcs
  have H:=mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hK
  exact h1.trans (H.trans_eq (by ring))

def actualStripLowerCycleLp (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (j:ℕ) (g:GlobalCloudL2):GlobalCloudL2:=
  actualTriangleSkewLp ρ hρ hρ1 (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1)) (actualDegreeOneStripL (j+1)) g

def actualStripUpperCycleLp (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (j:ℕ) (g:GlobalCloudL2):GlobalCloudL2:=
  actualTriangleSkewLp ρ hρ hρ1 (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j) (actualDegreeOneStripM j) g

def actualStripPlaquetteCycleLp (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (j:ℕ) (g:GlobalCloudL2):GlobalCloudL2:=
  actualPlaquetteSkewLp ρ hρ hρ1 (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1)) (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j) g

def actualStripEndpointCycleLp (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (g:GlobalCloudL2):GlobalCloudL2:=
  actualTriangleSkewLp ρ hρ hρ1 (actualDegreeOneStripL 0) (actualDegreeOneStripM 0) (actualDegreeOneStripH 0) g

theorem actualStripLowerCycleSectorSum (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (I:Finset ℕ) (u g:GlobalCloudL2)
    (hu:actualGlobalReferenceExchangeEnergy u≠⊤) (hg:actualGlobalReferenceExchangeEnergy g≠⊤):
    ∑j∈I,‖inner ℂ u (actualStripLowerCycleLp ρ hρ hρ1 j g)‖≤
      108*(actualLocalPermutationWordBound 3:ℝ)*Real.sqrt (actualGlobalReferenceExchangeEnergy u).toReal*
        Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal:=by
  have H:=actualFiniteCycleSectorSum I (fun j=>inner ℂ u (actualStripLowerCycleLp ρ hρ hρ1 j g))
    (fun j=>actualStripLowerPathMass j u) (fun j=>actualStripLowerPathMass j g) (54*actualLocalPermutationWordBound 3:ℝ)
    (2*(actualGlobalReferenceExchangeEnergy u).toReal) (2*(actualGlobalReferenceExchangeEnergy g).toReal)
    (by positivity) (fun j _=>by unfold actualStripLowerPathMass actualTrianglePathSwapMass;positivity)
    (fun j _=>by unfold actualStripLowerPathMass actualTrianglePathSwapMass;positivity)
    (fun j _=>actualTriangleSkewLpSector ρ hρ hρ1 _ _ _
      (by simp [actualDegreeOneStripM]) (by simp [actualDegreeOneStripM,actualDegreeOneStripL])
      (by simp [actualDegreeOneStripM,actualDegreeOneStripL]) u g)
    (actualStripLowerMassOverlap I u hu) (actualStripLowerMassOverlap I g hg)
  apply H.trans_eq
  rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
  have h:=Real.sq_sqrt (by norm_num:0≤(2:ℝ))
  calc
    _=54*(actualLocalPermutationWordBound 3:ℝ)*(Real.sqrt 2)^2*Real.sqrt (actualGlobalReferenceExchangeEnergy u).toReal*Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal:=by ring
    _=_:=by rw [h];ring

theorem actualStripUpperCycleSectorSum (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (I:Finset ℕ) (u g:GlobalCloudL2)
    (hu:actualGlobalReferenceExchangeEnergy u≠⊤) (hg:actualGlobalReferenceExchangeEnergy g≠⊤):
    ∑j∈I,‖inner ℂ u (actualStripUpperCycleLp ρ hρ hρ1 j g)‖≤
      108*(actualLocalPermutationWordBound 3:ℝ)*Real.sqrt (actualGlobalReferenceExchangeEnergy u).toReal*
        Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal:=by
  have H:=actualFiniteCycleSectorSum I (fun j=>inner ℂ u (actualStripUpperCycleLp ρ hρ hρ1 j g))
    (fun j=>actualStripUpperPathMass j u) (fun j=>actualStripUpperPathMass j g) (54*actualLocalPermutationWordBound 3:ℝ)
    (2*(actualGlobalReferenceExchangeEnergy u).toReal) (2*(actualGlobalReferenceExchangeEnergy g).toReal)
    (by positivity) (fun j _=>by unfold actualStripUpperPathMass actualTrianglePathSwapMass;positivity)
    (fun j _=>by unfold actualStripUpperPathMass actualTrianglePathSwapMass;positivity)
    (fun j _=>actualTriangleSkewLpSector ρ hρ hρ1 _ _ _
      (by simp [actualDegreeOneStripH]) (by simp [actualDegreeOneStripH,actualDegreeOneStripM])
      (by simp [actualDegreeOneStripH,actualDegreeOneStripM]) u g)
    (actualStripUpperMassOverlap I u hu) (actualStripUpperMassOverlap I g hg)
  apply H.trans_eq
  rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
  have h:=Real.sq_sqrt (by norm_num:0≤(2:ℝ))
  calc
    _=54*(actualLocalPermutationWordBound 3:ℝ)*(Real.sqrt 2)^2*Real.sqrt (actualGlobalReferenceExchangeEnergy u).toReal*Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal:=by ring
    _=_:=by rw [h];ring

theorem actualStripPlaquetteCycleSectorSum (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (I:Finset ℕ) (u g:GlobalCloudL2)
    (hu:actualGlobalReferenceExchangeEnergy u≠⊤) (hg:actualGlobalReferenceExchangeEnergy g≠⊤):
    ∑j∈I,‖inner ℂ u (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)‖≤
      288*(actualLocalPermutationWordBound 4:ℝ)*Real.sqrt (actualGlobalReferenceExchangeEnergy u).toReal*
        Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal:=by
  have H:=actualFiniteCycleSectorSum I (fun j=>inner ℂ u (actualStripPlaquetteCycleLp ρ hρ hρ1 j g))
    (fun j=>actualStripPlaquettePathMass j u) (fun j=>actualStripPlaquettePathMass j g) (72*actualLocalPermutationWordBound 4:ℝ)
    (4*(actualGlobalReferenceExchangeEnergy u).toReal) (4*(actualGlobalReferenceExchangeEnergy g).toReal)
    (by positivity) (fun j _=>by unfold actualStripPlaquettePathMass actualPlaquettePathSwapMass;positivity)
    (fun j _=>by unfold actualStripPlaquettePathMass actualPlaquettePathSwapMass;positivity)
    (fun j _=>actualPlaquetteSkewLpSector ρ hρ hρ1 _ _ _ _
      (by simp [actualDegreeOneStripM]) (by simp [actualDegreeOneStripM,actualDegreeOneStripH])
      (by simp [actualDegreeOneStripM,actualDegreeOneStripH]) (by simp [actualDegreeOneStripM,actualDegreeOneStripH])
      (by simp [actualDegreeOneStripM,actualDegreeOneStripH]) (by simp [actualDegreeOneStripH]) u g)
    (actualStripPlaquetteMassOverlap I u hu) (actualStripPlaquetteMassOverlap I g hg)
  apply H.trans_eq
  rw [Real.sqrt_mul (by norm_num:0≤(4:ℝ)),Real.sqrt_mul (by norm_num:0≤(4:ℝ))]
  norm_num
  ring

#print axioms actualStripLowerCycleSectorSum
#print axioms actualStripUpperCycleSectorSum
#print axioms actualStripPlaquetteCycleSectorSum
end
end ASEPTwoPin
