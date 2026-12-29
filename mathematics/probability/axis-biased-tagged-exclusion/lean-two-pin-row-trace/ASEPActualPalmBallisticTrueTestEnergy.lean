import ASEPActualPalmBallisticGraphTestNorm
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmHomogeneousMassExact (n:ℕ) (f:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0):
    homogeneousSqMass n f=ENNReal.ofReal (‖f‖^2):=by
  rw [show ‖f‖^2=∑'B:Finset Site,‖f B‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) f,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (actualReferenceVecL2 f)]
  unfold homogeneousSqMass
  apply tsum_congr;intro B
  split_ifs with h
  · rfl
  · simp [hf B h]

theorem actualPalmHomogeneousReferenceDegreeSum (n:ℕ) (f:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0):
    (∑'k:ℕ,((k+1:ℕ):ℝ≥0∞)*complexExchangeEnergy k (actualCloudDegreeRestriction f k))=
      ((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n f:=by
  rw [tsum_eq_single n]
  · rw [actualPalmReferenceEnergyDegreeRestriction]
  · intro k hk
    have he:actualCloudDegreeRestriction f k=0:=by
      funext B;unfold actualCloudDegreeRestriction;split_ifs with h
      · exact hf B (h.trans_ne hk)
      · rfl
    rw [he]
    have hzero:complexExchangeEnergy k (0:Finset Site→ℂ)=0:=by
      unfold complexExchangeEnergy
      have hz:∀e:MarkedEdge,fullMarkedMass k (0:Finset Site→ℂ) e=0:=by
        intro e;unfold fullMarkedMass;split_ifs <;> simp [markedNorm]
      change (∑'e:MarkedEdge,fullMarkedMass k (0:Finset Site→ℂ) e)=0
      simp_rw [hz,tsum_zero]
    rw [hzero,mul_zero]

theorem actualPalmBallisticTestTrueGraphEnergyBound (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (htC:actualPalmReferenceUpperConstant p*((n+1:ℕ):ℝ≥0∞)≤ENNReal.ofReal (t/4))
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    ∃ a∈(actualPalmDegreeGraph ρ p n).topologicalClosure,a.1=H ∧
      ENNReal.ofReal lam*ENNReal.ofReal (‖a.1‖^2)+ENNReal.ofReal (-(inner ℂ a.1 a.2).re)≤
      ENNReal.ofReal ((w*(actualBallisticDriftBound ρ v)^α)^2)*
        (∫⁻ z:UnitTorus2,ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z))):=by
  intro H inv g d Ψ
  have hH:∀ B,B.card≠n→H B=0:=actualBallisticTestHomogeneous n hn lam t w α ρ hlam ht hα v u
  have hdeg:actualDegreeAtMost n H:=fun B hB=>hH B (by omega)
  obtain ⟨a,ha,he⟩:=actualPalmDegreeGraphFirstRangeContains ρ hρ hρ1 p hp hpos n H hdeg
  refine ⟨a,ha,he,?_⟩
  have hUpper:=actualPalmClosedDegreeGraphReferenceUpper ρ hρ hρ1 p hp hpos n a ha
  rw [he,actualPalmFiniteDegreeWeightedReferenceEq n H hdeg,actualPalmHomogeneousReferenceDegreeSum n H hH] at hUpper
  have hU:ENNReal.ofReal (-(inner ℂ a.1 a.2).re)≤ENNReal.ofReal (t/4)*complexExchangeEnergy n H:=by
    calc
      _≤actualPalmReferenceUpperConstant p*(((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n H):=by simpa only [he] using hUpper
      _=(actualPalmReferenceUpperConstant p*((n+1:ℕ):ℝ≥0∞))*complexExchangeEnergy n H:=by ring
      _≤_:=mul_le_mul_right' htC _
  have hh:ENNReal.ofReal (‖a.1‖^2)=homogeneousSqMass n H:=by rw [he,actualPalmHomogeneousMassExact n H hH]
  rw [hh]
  exact (add_le_add_left hU _).trans (actualBallisticTestCloudGraphEnergyBound n hn lam t w α ρ hlam ht hα v u)

#print axioms actualPalmHomogeneousMassExact
#print axioms actualPalmHomogeneousReferenceDegreeSum
#print axioms actualPalmBallisticTestTrueGraphEnergyBound
end
end ASEPTwoPin
