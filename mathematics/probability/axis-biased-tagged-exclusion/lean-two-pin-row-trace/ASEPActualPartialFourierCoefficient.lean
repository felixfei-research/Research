import ASEPActualPartialFourierL2
open Finset BigOperators ENNReal MeasureTheory Set Filter TopologicalSpace UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle) := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle)
  infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def jointIndex (m k:ℤ):Fin 2→ℤ := ![m,k]

theorem mFourier_pair (m k:ℤ) (q:UnitAddCircle×UnitAddCircle):
    mFourier (-jointIndex m k) (torusPair.symm q)=fourier (-m) q.1*fourier (-k) q.2:=by
  unfold mFourier
  simp only [ContinuousMap.coe_mk,Fin.prod_univ_two,Pi.neg_apply]
  rfl

def partialMode2 (m k:ℤ) (v:TorusL2) (q:UnitAddCircle×UnitAddCircle):ℂ:=
  fourier (-k) q.2*horizontalMode m v q

theorem partialMode2_integrable (m k:ℤ) (v:TorusL2):
    Integrable (partialMode2 m k v) ((volume:Measure UnitAddCircle).prod volume):=by
  have hm:MemLp (partialMode2 m k v) 2 ((volume:Measure UnitAddCircle).prod volume):=by
    apply (horizontalMode_memLp m v).mono
    · exact ((fourier (-k)).continuous.comp continuous_snd).aestronglyMeasurable.mul (horizontalMode_memLp m v).aestronglyMeasurable
    · apply Filter.Eventually.of_forall;intro q
      rw [partialMode2,norm_mul,fourier_apply,Circle.norm_coe,one_mul]
  exact hm.integrable (by norm_num)

theorem actualPartialFourierCoeff (m k:ℤ) (v:TorusL2):
    mFourierCoeff v (jointIndex m k)=∫ y:UnitAddCircle,fourier (-k) y*partialVerticalSpectrum m v y:=by
  unfold mFourierCoeff
  have hp:= (MeasurePreserving.symm torusPair torusPair_measurePreserving).integral_comp torusPair.symm.measurableEmbedding
    (fun z:UnitTorus2=> mFourier (-jointIndex m k) z • v z)
  change (∫ z:UnitTorus2, mFourier (-jointIndex m k) z • v z ∂(volume:Measure UnitTorus2))=_
  rw [←hp]
  have he: (fun q:UnitAddCircle×UnitAddCircle=>mFourier (-jointIndex m k) (torusPair.symm q) • v (torusPair.symm q))=partialMode2 m k v:=by
    funext q
    rw [mFourier_pair]
    unfold partialMode2 horizontalMode productSpectrum
    simp only [smul_eq_mul]
    ring
  rw [he,integral_prod_symm _ (partialMode2_integrable m k v)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall;intro y
  unfold partialMode2 partialVerticalSpectrum
  exact integral_const_mul (fourier (-k) y) (fun x:UnitAddCircle=>horizontalMode m v (x,y))

theorem actualUnitScaleMPUnit :
    MeasurePreserving unitToMomentum (volume:Measure UnitAddCircle) (AddCircle.haarAddCircle:Measure MomentumCircle) :=by
  change MeasurePreserving unitToMomentum (AddCircle.haarAddCircle:Measure UnitAddCircle) (AddCircle.haarAddCircle:Measure MomentumCircle)
  rw [unitHaar_eq_volume]
  exact actualUnitMomentumMeasurePreserving

def partialMomentumFn (m:ℤ) (v:TorusL2) (y:MomentumCircle):ℂ:=
  partialVerticalSpectrum m v (unitToMomentum.symm y)

theorem partialMomentum_memLp (m:ℤ) (v:TorusL2):MemLp (partialMomentumFn m v) 2 AddCircle.haarAddCircle:=
  (partialVertical_memLp m v).comp_measurePreserving (MeasurePreserving.symm unitToMomentum.toMeasurableEquiv actualUnitScaleMPUnit)

def partialMomentumLp (m:ℤ) (v:TorusL2):MomentumL2:=
  (partialMomentum_memLp m v).toLp _

theorem actualPartialMomentumCoeff (m k:ℤ) (v:TorusL2):
    spectrumToOrbit (partialMomentumLp m v) k=mFourierCoeff v (jointIndex m k):=by
  rw [actualPartialFourierCoeff]
  unfold spectrumToOrbit
  rw [fourierBasis_repr,fourierCoeff]
  have he: (fun y:MomentumCircle=>fourier (-k) y • partialMomentumLp m v y)=ᵐ[AddCircle.haarAddCircle]
      (fun y:MomentumCircle=>fourier (-k) y*partialMomentumFn m v y):=by
    filter_upwards [(partialMomentum_memLp m v).coeFn_toLp] with y hy
    change partialMomentumLp m v y=partialMomentumFn m v y at hy
    rw [hy,smul_eq_mul]
  rw [integral_congr_ae he]
  have h:=actualUnitScaleMPUnit.integral_comp unitToMomentum.toMeasurableEquiv.measurableEmbedding
    (fun y:MomentumCircle=>fourier (-k) y*partialMomentumFn m v y)
  rw [←h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall;intro y
  change fourier (-k) (unitToMomentum y)*partialMomentumFn m v (unitToMomentum y)=fourier (-k) y*partialVerticalSpectrum m v y
  rw [unitToMomentum_fourier]
  simp [partialMomentumFn]

#print axioms actualPartialFourierCoeff
#print axioms actualPartialMomentumCoeff
end
end ASEPTwoPin
