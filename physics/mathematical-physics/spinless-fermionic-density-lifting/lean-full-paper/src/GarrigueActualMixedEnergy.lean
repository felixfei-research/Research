import GarrigueActualConstrainedEnergy
import GarrigueFiniteTsum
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

def actualMixedEnergy {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (p:lp (fun _:ι=>V Ω) 2) : ℝ :=
  columnProbeEnergy («V»:=V Ω) (K:=L) (actualEnergyProbes (N:=N) (d:=d) (Ω:=Ω) hw hf hC h) p

#print axioms actualMixedEnergy
end GarrigueFull
