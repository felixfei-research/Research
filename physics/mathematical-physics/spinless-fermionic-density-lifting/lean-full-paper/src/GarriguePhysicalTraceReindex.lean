import GarriguePhysicalCovariance
import GarrigueCanonicalGraphReindex
import GarrigueActualMixedEnergy
set_option maxHeartbeats 2000000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι κ:Type*} [Countable ι] [Countable κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "L" => Lp ℂ 2 (volume:Measure (PhysicalConfig d N))
local notation "V" => (complexFermionGraph (N:=N) (d:=d))
local notation "E" => (Fin (d+1)→ℝ)

theorem physicalMixedTrace_reindex {Ω:Set X}
    (b:HilbertBasis κ ℂ L) (p:lp (fun _:ι=>V Ω) 2)
    (hm:‖physicalGraphColumns (N:=N) (d:=d) p‖^2=1) :
    ∃ q:lp (fun _:κ=>V Ω) 2,
      ensembleOperator q=ensembleOperator p ∧
      ensembleOperator (physicalGraphColumns (N:=N) (d:=d) q)=ensembleOperator (physicalGraphColumns (N:=N) (d:=d) p) :=
  canonicalGraph_reindex (euclideanFermionValueCLM Ω) (euclideanFermionValueCLM_injective Ω) p b hm

theorem physicalMixedEnergy_covariance {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (p:lp (fun _:ι=>V Ω) 2) (q:lp (fun _:κ=>V Ω) 2)
    (he:ensembleOperator (physicalGraphColumns (N:=N) (d:=d) p)=ensembleOperator (physicalGraphColumns (N:=N) (d:=d) q)) :
    actualMixedEnergy hw hf hC h p=actualMixedEnergy hw hf hC h q := by
  have he' : ensembleOperator p=ensembleOperator q :=
    ensembleOperator_lifted_equal (euclideanFermionValueCLM Ω) (euclideanFermionValueCLM_injective Ω)
      p (hilbertColumn_summable p) q (hilbertColumn_summable q) he
  exact columnProbeEnergy_covariance («V»:=V Ω) (K:=Lp ℂ 2 (volume:Measure X)) (actualEnergyProbes (N:=N) (d:=d) (Ω:=Ω) hw hf hC h) p q he'

#print axioms physicalMixedTrace_reindex
#print axioms physicalMixedEnergy_covariance
end GarrigueFull
