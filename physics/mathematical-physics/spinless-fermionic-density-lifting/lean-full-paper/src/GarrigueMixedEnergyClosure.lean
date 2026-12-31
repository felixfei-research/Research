import GarrigueMixedEnergyFinalize
import GarriguePhysicalMixedLimitConstraints
import GarriguePhysicalGraphNorm

set_option maxHeartbeats 1300000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι κ:Type*} [Countable ι] [Countable κ] [DecidableEq κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

theorem mixedEnergy_density_closed {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (p:ℕ→lp (fun _:ι=>V Ω) 2) (a:ℕ→P→ℝ) (a₀:P→ℝ)
    (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,physicalColumnDensity (N:=N) (d:=d) (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (hm:∀ n,‖physicalGraphColumns (N:=N) (d:=d) (p n)‖^2=1)
    (B:ℝ) (hB:0≤B) (hE:∀ n,actualMixedEnergy (N:=N) (d:=d) hw hf hC h (p n)≤B)
    (D:ℝ) (hD:∀ n,(∫ x,a n x^2)≤D) (b:HilbertBasis κ ℂ L) :
    ∃ v:lp (fun _:κ=>V Ω) 2,‖physicalGraphColumns (N:=N) (d:=d) v‖^2=1 ∧
      physicalColumnDensity (N:=N) (d:=d) v=ᵐ[volume] (fun x=>a₀ x^2) ∧ actualMixedEnergy hw hf hC h v≤B :=
  physicalEnergyData_finalize (N:=N) (d:=d) (ι:=ι) (κ:=κ) p
    (actualMixedEnergy (N:=N) (d:=d) (ι:=κ) (Ω:=Ω) hw hf hC h) B
    (physicalMixed_energy_data (N:=N) (d:=d) (ι:=ι) (κ:=κ) hw hf hC h p a a₀ hMeas hMeas₀ hI hI₀ hρ hConv hm B hB hE b)
     a a₀ hMeas hMeas₀ hI hI₀ hρ hConv hm D hD

#print axioms mixedEnergy_density_closed
end GarrigueFull
