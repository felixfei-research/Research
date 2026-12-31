import GarrigueMixedEnergyData
import GarrigueEnergyClosureGenericData

set_option maxHeartbeats 1200000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι κ:Type*} [Countable ι] [Countable κ] [DecidableEq κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

theorem physicalEnergyData_finalize {Ω:Set X} (p:ℕ→lp (fun _:ι=>V Ω) 2)
    (F:lp (fun _:κ=>V Ω) 2→ℝ) (B:ℝ) (hData:physicalEnergyClosureData p F B)
    (a:ℕ→P→ℝ) (a₀:P→ℝ) (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,physicalColumnDensity (N:=N) (d:=d) (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (hm:∀ n,‖physicalGraphColumns (N:=N) (d:=d) (p n)‖^2=1)
    (D:ℝ) (hD:∀ n,(∫ x,a n x^2)≤D) :
    ∃ v:lp (fun _:κ=>V Ω) 2,‖physicalGraphColumns (N:=N) (d:=d) v‖^2=1 ∧
      physicalColumnDensity (N:=N) (d:=d) v=ᵐ[volume] (fun x=>a₀ x^2) ∧ F v≤B := by
  have h := energyClosureGeneric_finalize (euclideanFermionValueCLM (N:=N) (d:=d) Ω) p F B hData
    (fun v=>‖physicalGraphColumns (N:=N) (d:=d) v‖^2=1 ∧
      physicalColumnDensity (N:=N) (d:=d) v=ᵐ[volume] (fun x=>a₀ x^2))
    (fun q v φ hφ hCov hT=>physicalMixed_limit_constraints (N:=N) (d:=d) (ι:=ι) (κ:=κ) p q v φ hφ hCov hT
      a a₀ hMeas hMeas₀ hI hI₀ hρ hConv hm D hD)
  obtain ⟨v,⟨hmV,hρV⟩,hE⟩:=h
  exact ⟨v,hmV,hρV,hE⟩

#print axioms physicalEnergyData_finalize
end GarrigueFull
