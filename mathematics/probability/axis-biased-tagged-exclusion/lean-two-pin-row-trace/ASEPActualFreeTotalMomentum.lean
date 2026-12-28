import ASEPActualReferenceWeightedIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

abbrev FreeTupleIndex (n:ℕ):=Fin n×Fin 2
abbrev FreeTupleTorus (n:ℕ):=UnitAddTorus (FreeTupleIndex n)
abbrev FreeTupleL2 (n:ℕ):=Lp ℂ 2 (volume:Measure (FreeTupleTorus n))
abbrev FreeTupleSequence (n:ℕ):=lp (fun _:FreeTupleIndex n→ℤ=>ℂ) 2

def freeDiagonalIndex {n:ℕ} (p:Fin 2→ℤ):FreeTupleIndex n→ℤ:=fun i=>p i.2

def freeTotalMomentum {n:ℕ} (z:FreeTupleTorus n):UnitTorus2:=fun j=>∑ i:Fin n,z (i,j)

theorem fourier_sum_position (m:ℤ) (s:Finset α) (f:α→UnitAddCircle):
    fourier m (∑ i∈s,f i)=∏ i∈s,fourier m (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha,←ih]
    rw [fourier_apply,fourier_apply,fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem freeDiagonalCharacter {n:ℕ} (p:Fin 2→ℤ) (z:FreeTupleTorus n):
    mFourier (freeDiagonalIndex (n:=n) p) z=mFourier p (freeTotalMomentum z):=by
  unfold mFourier freeDiagonalIndex freeTotalMomentum
  simp only [ContinuousMap.coe_mk]
  simp_rw [fourier_sum_position]
  rw [←Finset.univ_product_univ,Finset.prod_product,Finset.prod_comm]

theorem freeMonomial_norm {n:ℕ} (p:FreeTupleIndex n→ℤ) (z:FreeTupleTorus n):‖mFourier p z‖=1:=by
  unfold mFourier
  simp only [ContinuousMap.coe_mk,norm_prod,fourier_apply,Circle.norm_coe,Finset.prod_const_one]

def freeTupleSpectrum {n:ℕ} (u:FreeTupleSequence n):FreeTupleL2 n:=mFourierBasis.repr.symm u

theorem freeMonomialMemLp {n:ℕ} (p:FreeTupleIndex n→ℤ) (v:FreeTupleL2 n):
    MemLp (fun z:FreeTupleTorus n=>mFourier p z*v z) 2 volume:=by
  apply (Lp.memLp v).mono
  · exact (mFourier p).continuous.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro z
    rw [norm_mul,freeMonomial_norm,one_mul]

def freeSpectrumShift {n:ℕ} (p:FreeTupleIndex n→ℤ) (v:FreeTupleL2 n):FreeTupleL2 n:=
  (freeMonomialMemLp p v).toLp _
theorem freeSpectrumShift_ae {n:ℕ} (p:FreeTupleIndex n→ℤ) (v:FreeTupleL2 n):
    (freeSpectrumShift p v:FreeTupleTorus n→ℂ)=ᵐ[volume] fun z=>mFourier p z*v z:=
  (freeMonomialMemLp p v).coeFn_toLp

theorem freeSpectrumShift_coeff {n:ℕ} (p k:FreeTupleIndex n→ℤ) (v:FreeTupleL2 n):
    mFourierBasis.repr (freeSpectrumShift p v) k=mFourierBasis.repr v (k-p):=by
  rw [mFourierBasis_repr,mFourierBasis_repr,mFourierCoeff,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards [freeSpectrumShift_ae p v] with z hz
  rw [hz];simp only [smul_eq_mul]
  rw [←mul_assoc,←mFourier_add,show -k+p=-(k-p) by abel]

def freeTupleShift {n:ℕ} (p:FreeTupleIndex n→ℤ) (u:FreeTupleSequence n):FreeTupleSequence n:=
  mFourierBasis.repr (freeSpectrumShift p (freeTupleSpectrum u))

theorem freeTupleShift_val {n:ℕ} (p k:FreeTupleIndex n→ℤ) (u:FreeTupleSequence n):
    freeTupleShift p u k=u (k-p):=by rw [freeTupleShift,freeSpectrumShift_coeff,freeTupleSpectrum,LinearIsometryEquiv.apply_symm_apply]

theorem freeTupleDiagonalFourier {n:ℕ} (p:Fin 2→ℤ) (u:FreeTupleSequence n):
    (freeTupleSpectrum (freeTupleShift (freeDiagonalIndex p) u):FreeTupleTorus n→ℂ)=ᵐ[volume]
      fun z=>mFourier p (freeTotalMomentum z)*freeTupleSpectrum u z:=by
  unfold freeTupleShift freeTupleSpectrum
  rw [LinearIsometryEquiv.symm_apply_apply]
  simpa only [freeDiagonalCharacter] using freeSpectrumShift_ae (freeDiagonalIndex p) (mFourierBasis.repr.symm u)

#print axioms freeDiagonalCharacter
#print axioms freeTupleShift_val
#print axioms freeTupleDiagonalFourier
end
end ASEPTwoPin
