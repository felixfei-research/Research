import GarrigueColumnProbeEnergy

set_option maxHeartbeats 3000000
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
local notation "V" => complexFermionGraph
abbrev EnergyPairIndex (N:ℕ) := {p:Fin (N+1)×Fin (N+1)//p.1<p.2}
local notation "J" => (I ⊕ EnergyPairIndex N)

def actualEnergyProbes {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) : J→V Ω→L[ℂ] L :=
  Sum.elim (complexFermionJetMap Ω) (fun p=>physicalGraphPairCLM hw hf hC h p.val.1 p.val.2 (ne_of_lt p.property))

def actualPureEnergy {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (p:V Ω) : ℝ :=
  ∑ j:J,‖actualEnergyProbes hw hf hC h j p‖^2

theorem actualPureEnergy_nonneg {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (p:V Ω) : 0≤actualPureEnergy hw hf hC h p :=
  Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem actualPureEnergy_kinetic {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (p:V Ω) :
    physicalKinetic p≤actualPureEnergy hw hf hC h p := by
  unfold actualPureEnergy
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)

#print axioms actualPureEnergy_kinetic
end GarrigueFull
