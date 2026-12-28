import ASEPActualHalfShiftLogScalar
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem physicalMomentumRadius_sum {ι:Type*} (s:Finset ι) (z:ι→UnitTorus2):
    physicalMomentumRadius (∑ i∈s,z i)≤∑ i∈s,physicalMomentumRadius (z i):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz:physicalMomentumRadius (0:UnitTorus2)=0:=by
      have h0:actualPrincipalCoord (0:UnitAddCircle)=0:=by
        have hZ:unitToMomentum (0:UnitAddCircle)=0:=by simpa using unitToMomentum_mk 0
        have h:=actualPrincipal_minimal (0:UnitAddCircle) 0 (by simpa using hZ.symm)
        simpa using h
      unfold physicalMomentumRadius
      simp [h0]
    simp [hz]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (physicalMomentumRadius_add _ _).trans (add_le_add_left ih _)

def freeParticleMomentum {n:ℕ} (z:FreeTupleTorus n) (i:Fin n):UnitTorus2:=fun j=>z (i,j)

theorem freeTotalMomentum_sum {n:ℕ} (z:FreeTupleTorus n):
    freeTotalMomentum z=∑ i:Fin n,freeParticleMomentum z i:=by
  funext j
  simp only [freeTotalMomentum,freeParticleMomentum,Finset.sum_apply]

theorem freeTupleSymbol_sum {n:ℕ} (z:FreeTupleTorus n):
    freeTupleSymbol z=∑ i:Fin n,scalarTorusSymbol (freeParticleMomentum z i):=by
  unfold freeTupleSymbol scalarTorusSymbol freeParticleMomentum
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro i hi
  rw [Fin.sum_univ_two]
  have h0:jointIndex 1 0=Pi.single (0:Fin 2) (1:ℤ):=by funext j;fin_cases j <;> simp [jointIndex]
  have h1:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext j;fin_cases j <;> simp [jointIndex]
  rw [h0,h1,mFourier_single,mFourier_single]

theorem actualParentFreeSymbolGap (m n:ℕ) (hn:0<n) (hm:m≤n) (z:FreeTupleTorus m):
    (physicalMomentumRadius (freeTotalMomentum z))^2/(4*(n:ℝ))≤freeTupleSymbol z:=by
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  let a:=fun i:Fin m=>physicalMomentumRadius (freeParticleMomentum z i)
  have ha:∀ i,0≤a i:=fun _=>Real.sqrt_nonneg _
  have ht:physicalMomentumRadius (freeTotalMomentum z)≤∑ i:Fin m,a i:=by
    rw [freeTotalMomentum_sum]
    exact physicalMomentumRadius_sum Finset.univ (freeParticleMomentum z)
  have hs:(physicalMomentumRadius (freeTotalMomentum z))^2≤(∑ i:Fin m,a i)^2:=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (Finset.sum_nonneg (fun i _=>ha i))).2 ht
  have hcs:(∑ i:Fin m,a i)^2≤(m:ℝ)*∑ i:Fin m,a i^2:=by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ :Fin m=>(1:ℝ)) a
  have hsum: (1:ℝ)/4*∑ i:Fin m,a i^2≤freeTupleSymbol z:=by
    rw [freeTupleSymbol_sum,Finset.mul_sum]
    apply Finset.sum_le_sum;intro i hi
    have h:=actualSymbol_principal_coercive (freeParticleMomentum z i)
    change (1:ℝ)/4*(physicalMomentumRadius (freeParticleMomentum z i))^2≤_
    unfold physicalMomentumRadius
    rw [Real.sq_sqrt (by positivity)]
    have hpi:Real.pi^2≤16:=by nlinarith [Real.pi_le_four,Real.pi_pos]
    apply le_trans _ h
    have hp:0<Real.pi^2:=by positivity
    have hx:0≤(actualPrincipalCoord (freeParticleMomentum z i 0))^2+(actualPrincipalCoord (freeParticleMomentum z i 1))^2:=by positivity
    calc
      _≤(4*((actualPrincipalCoord (freeParticleMomentum z i 0))^2+(actualPrincipalCoord (freeParticleMomentum z i 1))^2))/Real.pi^2:=
        (le_div_iff₀ hp).2 (by nlinarith [mul_le_mul_of_nonneg_right hpi hx])
      _=_:=by ring
  have hS:0≤∑ i:Fin m,a i^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hmn:(m:ℝ)≤n:=by exact_mod_cast hm
  have hh: (physicalMomentumRadius (freeTotalMomentum z))^2≤(n:ℝ)*(∑ i:Fin m,a i^2):=
    hs.trans (hcs.trans (mul_le_mul_of_nonneg_right hmn hS))
  apply (div_le_iff₀ (by positivity:0<4*(n:ℝ))).2
  nlinarith [mul_le_mul_of_nonneg_right hsum (show 0≤4*(n:ℝ) by positivity)]

theorem actualPhysicalHalfShiftScalar (m n:ℕ) (hn:0<n) (hm:m≤n) (z:FreeTupleTorus m)
    (j:Fin 2) (hE:0<freeTupleSymbol z) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1):
    ENNReal.ofReal (|Real.sin (actualPrincipalCoord (freeTotalMomentum z j)/2)|)*
      (∫⁻ q:UnitTorus2 in shiftedRadiusDisk (freeTotalMomentum z) δ,
        ENNReal.ofReal (referenceFiberLog n (freeTotalMomentum z+q)/(freeTupleSymbol z+scalarTorusSymbol q)))≤
      ENNReal.ofReal (8320*δ*(Real.log (2+(n:ℝ)/δ^2))^2):=
  actualHalfShiftScalarBound n hn (freeTotalMomentum z) j (freeTupleSymbol z) δ hE hδ hδ1 (actualParentFreeSymbolGap m n hn hm z)


theorem actualPhysicalHalfShiftScalar_all (m n:ℕ) (hn:0<n) (hm:m≤n) (z:FreeTupleTorus m)
    (j:Fin 2) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1):
    ENNReal.ofReal (|Real.sin (actualPrincipalCoord (freeTotalMomentum z j)/2)|)*
      (∫⁻ q:UnitTorus2 in shiftedRadiusDisk (freeTotalMomentum z) δ,
        ENNReal.ofReal (referenceFiberLog n (freeTotalMomentum z+q)/(freeTupleSymbol z+scalarTorusSymbol q)))≤
      ENNReal.ofReal (8320*δ*(Real.log (2+(n:ℝ)/δ^2))^2):=by
  by_cases h:0<freeTupleSymbol z
  · exact actualPhysicalHalfShiftScalar m n hn hm z j h δ hδ hδ1
  · have h0:freeTupleSymbol z=0:=le_antisymm (le_of_not_gt h) (by unfold freeTupleSymbol;positivity)
    have hg:=actualParentFreeSymbolGap m n hn hm z
    rw [h0] at hg
    have hR:physicalMomentumRadius (freeTotalMomentum z)=0:=by
      have hpos:0<4*(n:ℝ):=by positivity
      have hh:physicalMomentumRadius (freeTotalMomentum z)^2≤0:=(div_le_iff₀ hpos).mp hg |>.trans (by simp)
      nlinarith [sq_nonneg (physicalMomentumRadius (freeTotalMomentum z))]
    have hS:=actualHalfShift_axis_le (freeTotalMomentum z) j
    rw [hR,zero_div] at hS
    have hS0:|Real.sin (actualPrincipalCoord (freeTotalMomentum z j)/2)|=0:=le_antisymm hS (abs_nonneg _)
    rw [hS0,ENNReal.ofReal_zero,zero_mul]
    exact zero_le _

#print axioms actualParentFreeSymbolGap
#print axioms actualPhysicalHalfShiftScalar
#print axioms actualPhysicalHalfShiftScalar_all
end
end ASEPTwoPin
