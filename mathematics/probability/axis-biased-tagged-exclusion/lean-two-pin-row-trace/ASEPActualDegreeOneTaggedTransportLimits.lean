import ASEPActualDegreeOneTaggedDriftSource
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmSiteIndex_injective:Function.Injective actualPalmSiteIndex:=by
  intro x y h
  apply Prod.ext
  · exact congrFun h 0
  · exact congrFun h 1

def actualPalmTaggedDriftSequence (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):JointOrbitSeq:=
  ∑i:Fin 4,actualPalmTaggedDriftCoeffWeight ρ p k i • lp.single 2 (actualPalmSiteIndex (actualNearestLanding i)) (1:ℂ)

theorem actualPalmTaggedDriftSequenceExact (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (x:Site):
    actualPalmTaggedDriftSequence ρ p k (actualPalmSiteIndex x)=actualPalmTaggedDriftCoeff ρ p k {x}:=by
  unfold actualPalmTaggedDriftSequence actualPalmTaggedDriftCoeff
  rw [lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl;intro i _
  change actualPalmTaggedDriftCoeffWeight ρ p k i*(lp.single 2 (actualPalmSiteIndex (actualNearestLanding i)) (1:ℂ):JointOrbitSeq) (actualPalmSiteIndex x)=_
  rw [lp.single_apply,Pi.single_apply]
  by_cases h:x=actualNearestLanding i
  · simp [h]
  · have h':actualPalmSiteIndex x≠actualPalmSiteIndex (actualNearestLanding i):=fun he=>h (actualPalmSiteIndex_injective he)
    have hh:{x}≠({actualNearestLanding i}:Finset Site):=fun he=>h (Finset.singleton_inj.mp he)
    simp [hh,h',Ne.symm h']

theorem actualPalmTaggedDriftSequenceFourier (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):
    (jointMomentumSpectrum (actualPalmTaggedDriftSequence ρ p k):UnitTorus2→ℂ)=ᵐ[volume] actualPalmTaggedFourierSource ρ p k:=by
  unfold jointMomentumSpectrum actualPalmTaggedDriftSequence
  rw [map_sum]
  simp_rw [map_smul,HilbertBasis.repr_symm_single]
  have hsum (t:Finset (Fin 4)):
      (↑↑(∑i∈t,actualPalmTaggedDriftCoeffWeight ρ p k i • mFourierBasis (actualPalmSiteIndex (actualNearestLanding i))):UnitTorus2→ℂ)=ᵐ[volume]
        fun z=>∑i∈t,actualPalmTaggedDriftCoeffWeight ρ p k i*mFourier (actualPalmSiteIndex (actualNearestLanding i)) z:=by
    induction t using Finset.induction_on with
    | empty=>simpa using Lp.coeFn_zero ℂ 2 (volume:Measure UnitTorus2)
    | insert i t hi ht=>
      rw [Finset.sum_insert hi]
      have hb: (mFourierBasis (actualPalmSiteIndex (actualNearestLanding i)):UnitTorus2→ℂ)=ᵐ[volume]
        mFourier (actualPalmSiteIndex (actualNearestLanding i)):=by rw [coe_mFourierBasis];exact coeFn_mFourierLp 2 _
      filter_upwards [Lp.coeFn_add (actualPalmTaggedDriftCoeffWeight ρ p k i • mFourierBasis (actualPalmSiteIndex (actualNearestLanding i)))
        (∑j∈t,actualPalmTaggedDriftCoeffWeight ρ p k j • mFourierBasis (actualPalmSiteIndex (actualNearestLanding j))),
        Lp.coeFn_smul (actualPalmTaggedDriftCoeffWeight ρ p k i) (mFourierBasis (actualPalmSiteIndex (actualNearestLanding i))),ht,hb] with z h1 h2 h3 h4
      rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,h3,h4,Finset.sum_insert hi]
  exact hsum Finset.univ

theorem actualPalmTaggedDegreeOneTransportLimits (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0):
    let v:=actualPalmTaggedVelocity p
    let F:=actualPalmTaggedFourierSource ρ p k
    Tendsto (fun lam:ℝ=>ENNReal.ofReal lam*(∫⁻ z:UnitTorus2,ENNReal.ofReal (‖actualDegreeOneTransportCorrector lam ρ v F z‖^2)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun lam:ℝ=>∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
      ‖actualDegreeOneTransportCorrector lam ρ v F z-actualDegreeOneTransportCorrector 0 ρ v F z‖^2))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
  dsimp only
  let C:=∑i:Fin 4,‖actualPalmTaggedDriftCoeffWeight ρ p k i‖
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  exact ⟨actualDegreeOneTransportBoundedSourceMass ρ hρ _ hv _ C hC (actualPalmTaggedFourierSourceBound ρ p k),
    actualDegreeOneTransportBoundedSourceStrong ρ hρ _ hv _ C hC (actualPalmTaggedFourierSourceBound ρ p k)⟩

#print axioms actualPalmTaggedDriftSequenceExact
#print axioms actualPalmTaggedDriftSequenceFourier
#print axioms actualPalmTaggedDegreeOneTransportLimits
end
end ASEPTwoPin
