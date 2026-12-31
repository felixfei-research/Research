import GarrigueActualMixedEnergy
import GarrigueProbeEnergySum
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ} {ι:Type*}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "L" => Lp ℂ 2 (volume:Measure X)
local notation "V" => (complexFermionGraph (N:=N) (d:=d))
local notation "J" => (I ⊕ EnergyPairIndex N)

theorem actualMixedEnergy_kinetic {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (p:lp (fun _:ι=>V Ω) 2) :
    (∑' j,physicalKinetic (p j))≤actualMixedEnergy hw hf hC h p :=
  (columnProbeEnergy_tsum (complexFermionJetMap (N:=N) (d:=d) Ω) p).le.trans
    (columnProbeEnergy_sum_elim_le (complexFermionJetMap (N:=N) (d:=d) Ω)
      (fun k:EnergyPairIndex N=>physicalGraphPairCLM (N:=N) (d:=d) (Ω:=Ω) hw hf hC h k.val.1 k.val.2 (ne_of_lt k.property)) p)

#print axioms actualMixedEnergy_kinetic
end GarrigueFull
