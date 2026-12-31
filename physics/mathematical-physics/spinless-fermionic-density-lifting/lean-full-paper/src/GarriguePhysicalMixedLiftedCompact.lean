import GarriguePhysicalCovariance
import GarrigueCanonicalGraphCompactGeneric
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι κ:Type*} [Countable ι] [Countable κ] [DecidableEq κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "I" => PhysicalAxis d N
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

theorem physicalMixed_lifted_compact {Ω:Set X} (p:ℕ→lp (fun _:ι=>V Ω) 2)
    (a:ℕ→P→ℝ) (a₀:P→ℝ) (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,physicalColumnDensity (N:=N) (d:=d) (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (B:ℝ) (hB:∀ n,(∑' j,physicalKinetic (N:=N) (d:=d) (p n j))≤B)
    (hm:∀ n,‖physicalGraphColumns (N:=N) (d:=d) (p n)‖^2=1)
    (b:HilbertBasis κ ℂ L) :
    canonicalGraphCompactData (euclideanFermionValueCLM (N:=N) (d:=d) Ω) p κ :=
  canonicalGraph_compact_lifted (euclideanFermionValueCLM (N:=N) (d:=d) Ω)
    (euclideanFermionValueCLM_injective Ω) p b hm
    (physicalCanonical_compact (N:=N) (d:=d) (ι:=ι) (κ:=κ) p a a₀ hMeas hMeas₀ hI hI₀ hρ hConv B hB hm b)

#print axioms physicalMixed_lifted_compact
end GarrigueFull
