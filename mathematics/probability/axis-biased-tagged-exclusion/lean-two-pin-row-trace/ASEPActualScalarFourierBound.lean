import ASEPActualScalarFourierEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def scalarTorusSymbol (z:UnitTorus2):ℝ:=
  ‖mFourier (jointIndex 1 0) z-1‖^2+‖mFourier (jointIndex 0 1) z-1‖^2

theorem scalarTorusSymbol_nonneg (z:UnitTorus2):0≤scalarTorusSymbol z:=by unfold scalarTorusSymbol;positivity

theorem scalarAxis_sum_le (r:Site→ℝ) (hr:∀ x,0≤r x) (hM:scalarSquareMass r≠⊤)
    (k:Fin 2→ℤ) (hk:k=jointIndex 1 0∨k=jointIndex 0 1):
    ENNReal.ofReal (∑' p:Fin 2→ℤ,‖scalarJointSeq r hr hM (p-k)-scalarJointSeq r hr hM p‖^2)≤scalarDirectedEnergy r:=by
  classical
  let u:=scalarJointSeq r hr hM
  have hs:Summable fun p:Fin 2→ℤ=>‖u (p-k)-u p‖^2:=by
    have he:∀ p:Fin 2→ℤ,actualAxisMomentumDiff k u p=u (p-k)-u p:=by
      intro p;change actualJointShift k u p-u p=_;rw [actualJointShift_val]
    simpa only [he] using jointSeq_sq_summable (actualAxisMomentumDiff k u)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs]
  let F:=fun p:Fin 2→ℤ=>(jointIndexEquiv (p-k),jointIndexEquiv p)
  have hi:Function.Injective F:=by
    intro p q h;exact jointIndexEquiv.injective (congrArg Prod.snd h)
  unfold scalarDirectedEnergy
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective hi _)
  apply ENNReal.tsum_le_tsum;intro p
  have hnb:neighbor (jointIndexEquiv (p-k)) (jointIndexEquiv p):=by
    rcases hk with rfl|rfl
    · change neighbor (p 0-1,p 1-0) (p 0,p 1);simp [neighbor]
    · change neighbor (p 0-0,p 1-1) (p 0,p 1);simp [neighbor]
  unfold scalarDirectedEnergyTerm
  change ENNReal.ofReal (‖(r (jointIndexEquiv (p-k)):ℂ)-(r (jointIndexEquiv p):ℂ)‖^2)≤
    if neighbor (jointIndexEquiv (p-k)) (jointIndexEquiv p) then ENNReal.ofReal ((r (jointIndexEquiv (p-k))-r (jointIndexEquiv p))^2) else 0
  rw [if_pos hnb,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem scalarAxis_integrable (k:Fin 2→ℤ) (u:JointOrbitSeq):
    Integrable (fun z:UnitTorus2=>‖mFourier k z-1‖^2*‖jointMomentumSpectrum u z‖^2) volume:=by
  let w:=actualAxisMomentumDiff k u
  have hspec:jointMomentumSpectrum w=jointSpectralShift k (jointMomentumSpectrum u)-jointMomentumSpectrum u:=by
    unfold w actualAxisMomentumDiff
    change mFourierBasis.repr.symm (actualJointShift k u-u)=_
    rw [map_sub]
    change jointMomentumSpectrum (actualJointShift k u)-jointMomentumSpectrum u=_
    unfold actualJointShift
    rw [jointMomentumSpectrum_inverse]
  have hI:Integrable (fun z:UnitTorus2=>‖jointMomentumSpectrum w z‖^(2:ℝ≥0∞).toReal) volume:=
      (Lp.memLp (jointMomentumSpectrum w)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hI':Integrable (fun z:UnitTorus2=>‖jointMomentumSpectrum w z‖^2) volume:=by simpa using hI
  apply hI'.congr
  rw [hspec]
  filter_upwards [Lp.coeFn_sub (jointSpectralShift k (jointMomentumSpectrum u)) (jointMomentumSpectrum u),
    jointSpectralShift_ae k (jointMomentumSpectrum u)] with z hz hz'
  rw [hz,Pi.sub_apply,hz',show mFourier k z*jointMomentumSpectrum u z-jointMomentumSpectrum u z=(mFourier k z-1)*jointMomentumSpectrum u z by ring,norm_mul,mul_pow]

theorem scalarFourierSymbolEnergy (r:Site→ℝ) (hr:∀ x,0≤r x) (hM:scalarSquareMass r≠⊤):
    ENNReal.ofReal (∫ z:UnitTorus2,scalarTorusSymbol z*‖jointMomentumSpectrum (scalarJointSeq r hr hM) z‖^2)≤2*scalarDirectedEnergy r:=by
  let u:=scalarJointSeq r hr hM
  unfold scalarTorusSymbol
  simp_rw [add_mul]
  rw [integral_add (scalarAxis_integrable _ u) (scalarAxis_integrable _ u)]
  have hn (k:Fin 2→ℤ):0≤∫ z:UnitTorus2,‖mFourier k z-1‖^2*‖jointMomentumSpectrum u z‖^2:=integral_nonneg (fun _=>by positivity)
  rw [ENNReal.ofReal_add (hn _) (hn _),scalarAxisFourierEnergy,scalarAxisFourierEnergy,two_mul]
  exact add_le_add (scalarAxis_sum_le r hr hM _ (Or.inl rfl)) (scalarAxis_sum_le r hr hM _ (Or.inr rfl))

#print axioms scalarAxis_sum_le
#print axioms scalarFourierSymbolEnergy
end
end ASEPTwoPin
