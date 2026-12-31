import GarrigueOriginalLiftingOpen
import GarrigueOriginalFullContinuity
import GarriguePhysicalBasisNoExtraAssumption
import GarrigueOriginalOperatorCompleteness
import GarriguePhysicalOperatorSupport
import GarriguePhysicalFiniteKineticTrace
import GarrigueOneParticleAllDecompositions
import GarrigueOneParticlePureNormalized
import GarriguePhysicalPairIntegrable
set_option maxHeartbeats 2200000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "I" => (Fin (m+2)×Fin (d+1))
local notation "L" => Lp ℂ 2 (volume:Measure (PhysicalConfig d (m+1)))
local notation "R" => ActualDensityState m d
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "L1" => Lp ℂ 2 (volume:Measure (PhysicalConfig d 0))

/-- Original paper Theorem 2 at particle number m+2; stronger open-domain form.
The energy is the actual real kinetic plus interaction integral; no form-bound
assumption or Hilbert-basis existence assumption is imposed. -/
theorem original_garrigue_paper_theorem2_N_ge_two {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty)
    (p:ℝ) (hp:OriginalPotentialExponent d p) (w wp wb:E→ℝ) (hw:Measurable w)
    (hNN:∀ᵐ x ∂volume,0≤w x) (hEven:∀ᵐ x ∂volume,w (-x)=w x)
    (hwp:MemLp wp (ENNReal.ofReal p) volume) (hwb:MemLp wb ⊤ volume) (hdec:w=ᵐ[volume] fun x=>wp x+wb x) :
    (∀ z:V (actualPhysicalProductDomain (m+1) Ω),
      (∀ i j:Fin (m+2),i≠j→Integrable (fun x:X=>w (x i-x j)*‖complexFermionValueMap (actualPhysicalProductDomain (m+1) Ω) z x‖^2) volume) ∧
      originalPureForm w z=
        (∑ i:I,∫ x:X,‖complexFermionJetMap (actualPhysicalProductDomain (m+1) Ω) i z x‖^2)+
        ∑ j:EnergyPairIndex (m+1),∫ x:X,w (x j.val.1-x j.val.2)*‖complexFermionValueMap (actualPhysicalProductDomain (m+1) Ω) z x‖^2) ∧
    Continuous (fun r:R Ω=>sInf (originalPureSearch w r)) ∧
    ∃ s:Set L,∃ b:HilbertBasis s ℂ L, Countable s ∧ Nonempty s ∧
      Continuous (fun r:R Ω=>sInf (originalMixedTraceSearch b w r)) := by
  obtain ⟨C,hC,h⟩:=original_realPotential_smoothBound (H:=ℂ) p hp w wp wb hw hwp hwb hdec
  refine ⟨fun z=>⟨fun i j hij=>originalPair_integrable w hw hNN hC h z i j hij,originalPureForm_real_integrals w hw hNN z⟩,
    original_garrigue_pure_continuity hΩ hne p hp w wp wb hw hwp hwb hdec,?_⟩
  obtain ⟨s,b,hc,hn⟩:=physical_L2_has_nonempty_basis (m+1) d
  letI : Countable s:=hc
  letI : Nonempty s:=hn
  classical
  exact ⟨s,b,hc,hn,original_garrigue_mixed_continuity hΩ hne b p hp w wp wb hw hwp hwb hdec⟩

/-- Original paper Theorem 2 at N=1, the two searches have precisely the
Weizsäcker value; the interaction has no pair and is irrelevant. -/
theorem original_garrigue_paper_theorem2_N_one {Ω:Set E} (hΩ:IsOpen Ω) :
    (∀ r:normalizedOneParticleRoot (d:=d) (Ω:=Ω),
      IsLeast (oneParticlePureNormalizedSearch r.val) (rootWeizsaecker r.val)) ∧
    Continuous (fun r:normalizedOneParticleRoot (d:=d) (Ω:=Ω)=>sInf (oneParticlePureNormalizedSearch r.val)) ∧
    ∃ s:Set L1,∃ b:HilbertBasis s ℂ L1, Countable s ∧ Nonempty s ∧
      (∀ r:normalizedOneParticleRoot (d:=d) (Ω:=Ω),IsLeast (oneParticlePhysicalTraceSearch b r) (rootWeizsaecker r.val)) ∧
      Continuous (fun r:normalizedOneParticleRoot (d:=d) (Ω:=Ω)=>sInf (oneParticlePhysicalTraceSearch b r)) := by
  refine ⟨fun r=>oneParticlePureNormalized_exact hΩ r.val r.property,original_garrigue_oneParticle_pure_continuity hΩ,?_⟩
  obtain ⟨s,b,hc,hn⟩:=physical_L2_has_nonempty_basis 0 d
  letI : Countable s:=hc
  letI : Nonempty s:=hn
  classical
  exact ⟨s,b,hc,hn,fun r=>oneParticlePhysicalTrace_exact hΩ b r,oneParticlePhysicalTrace_continuous hΩ b⟩

#print axioms original_garrigue_strong_lift_and_open
#print axioms original_garrigue_paper_theorem2_N_ge_two
#print axioms original_garrigue_paper_theorem2_N_one
#print axioms originalMixedTrace_all_decompositions
#print axioms oneParticleTrace_all_decompositions
#print axioms physical_finite_kinetic_trace_equivalence
#print axioms physicalMixedOperator_supported
end GarrigueFull
