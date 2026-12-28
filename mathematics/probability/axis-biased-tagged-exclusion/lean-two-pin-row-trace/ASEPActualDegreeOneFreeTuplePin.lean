import ASEPActualDegreeOneBulkResidualCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualOneTupleIndexEquiv:FreeTupleIndex 1≃Fin 2:=Equiv.uniqueProd (Fin 2) (Fin 1)
def actualOneTupleTorusEquiv:FreeTupleTorus 1≃ᵐ UnitTorus2:=
  MeasurableEquiv.piCongrLeft (fun _:Fin 2=>UnitAddCircle) actualOneTupleIndexEquiv

theorem actualOneTupleTorusEquiv_MP:MeasurePreserving actualOneTupleTorusEquiv (volume:Measure (FreeTupleTorus 1)) (volume:Measure UnitTorus2):=by
  unfold actualOneTupleTorusEquiv
  rw [volume_pi,volume_pi]
  exact measurePreserving_piCongrLeft (fun _:Fin 2=>(volume:Measure UnitAddCircle)) actualOneTupleIndexEquiv

theorem actualOneTupleTorusEquiv_apply (z:FreeTupleTorus 1):actualOneTupleTorusEquiv z=freeTotalMomentum z:=by
  funext j
  unfold freeTotalMomentum
  rw [Fin.sum_univ_one]
  rfl

theorem actualOneTupleSymbol (z:FreeTupleTorus 1):
    freeTupleSymbol z=scalarTorusSymbol (actualOneTupleTorusEquiv z):=by
  unfold freeTupleSymbol scalarTorusSymbol
  rw [←actualOneTupleIndexEquiv.symm.sum_comp]
  change (∑ j:Fin 2,‖fourier 1 (z (0,j))-1‖^2)=_
  rw [Fin.sum_univ_two,actualOneTupleTorusEquiv_apply]
  have h0:jointIndex 1 0=Pi.single 0 1:=by funext i;fin_cases i <;> rfl
  have h1:jointIndex 0 1=Pi.single 1 1:=by funext i;fin_cases i <;> rfl
  rw [h0,h1,mFourier_single,mFourier_single]
  change _=‖fourier 1 (freeTotalMomentum z 0)-1‖^2+‖fourier 1 (freeTotalMomentum z 1)-1‖^2
  unfold freeTotalMomentum
  rw [Fin.sum_univ_one,Fin.sum_univ_one]

def actualOneTupleLine (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):JointOrbitSeq:=
  ⟨fun q=>g {(q 0,q 1)},memℓp_gen (by
    have h:=hg.comp_injective (show Function.Injective (fun q:Fin 2→ℤ=>({(q 0,q 1)}:Finset Site)) by
      intro x y h
      have he:=Finset.singleton_inj.mp h
      funext i;fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he)
    simpa using h)⟩

theorem actualOneTupleSequenceExact (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (q:Fin 2→ℤ):
    actualFreeTupleSeq 1 g hg (freeDiagonalIndex q)=actualOneTupleLine g hg q:=by
  change tupleZeroExtension g (freeTupleIndexEquiv 1 (freeDiagonalIndex q))=_
  unfold tupleZeroExtension
  have hi:Function.Injective (freeTupleIndexEquiv 1 (freeDiagonalIndex q)):=fun i j _=>Subsingleton.elim i j
  rw [if_pos hi]
  unfold tupleCloud
  have h:Finset.univ.image (freeTupleIndexEquiv 1 (freeDiagonalIndex q))={(q 0,q 1)}:=by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      rfl
    · intro hx
      exact ⟨0,hx.symm⟩
  rw [h]
  norm_num [actualOneTupleLine]

def actualOneTupleTransportL2 (u:TorusL2):FreeTupleL2 1:=
  ((Lp.memLp u).comp_measurePreserving actualOneTupleTorusEquiv_MP).toLp _

theorem actualOneTupleSpectrumExact (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    freeTupleSpectrum (actualFreeTupleSeq 1 g hg)=actualOneTupleTransportL2 (jointMomentumSpectrum (actualOneTupleLine g hg)):=by
  apply mFourierBasis.repr.injective
  apply Subtype.ext
  funext q
  let k:Fin 2→ℤ:=fun j=>q (0,j)
  have hq:q=freeDiagonalIndex k:=by funext i;rcases i with ⟨i,j⟩;fin_cases i;rfl
  change mFourierBasis.repr (freeTupleSpectrum (actualFreeTupleSeq 1 g hg)) q=mFourierBasis.repr (actualOneTupleTransportL2 (jointMomentumSpectrum (actualOneTupleLine g hg))) q
  rw [hq,show mFourierBasis.repr (freeTupleSpectrum (actualFreeTupleSeq 1 g hg)) (freeDiagonalIndex k)=actualFreeTupleSeq 1 g hg (freeDiagonalIndex k) by unfold freeTupleSpectrum;rw [LinearIsometryEquiv.apply_symm_apply],actualOneTupleSequenceExact,mFourierBasis_repr]
  have hh:(actualOneTupleTransportL2 (jointMomentumSpectrum (actualOneTupleLine g hg)):FreeTupleTorus 1→ℂ)=ᵐ[volume] (jointMomentumSpectrum (actualOneTupleLine g hg)) ∘ actualOneTupleTorusEquiv:=
    ((Lp.memLp (jointMomentumSpectrum (actualOneTupleLine g hg))).comp_measurePreserving actualOneTupleTorusEquiv_MP).coeFn_toLp
  have hcoeff:actualOneTupleLine g hg k=mFourierCoeff (jointMomentumSpectrum (actualOneTupleLine g hg)) k:=by
    rw [←mFourierBasis_repr]
    unfold jointMomentumSpectrum
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hcoeff]
  unfold mFourierCoeff
  rw [←actualOneTupleTorusEquiv_MP.integral_comp actualOneTupleTorusEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hh] with z hz
  rw [hz,Function.comp_apply,show -(freeDiagonalIndex k:FreeTupleIndex 1→ℤ)=freeDiagonalIndex (-k) by funext i;rfl,freeDiagonalCharacter,actualOneTupleTorusEquiv_apply]

#print axioms actualOneTupleTorusEquiv_MP
#print axioms actualOneTupleSymbol
#print axioms actualOneTupleSpectrumExact
end
end ASEPTwoPin
