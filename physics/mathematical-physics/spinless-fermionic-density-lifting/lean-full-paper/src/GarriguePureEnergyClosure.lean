import GarriguePureLimitConstraints
import GarriguePhysicalGraphNorm

set_option maxHeartbeats 1400000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

theorem pureEnergy_density_closed {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (p:ℕ→V Ω) (a:ℕ→P→ℝ) (a₀:P→ℝ)
    (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,pureGraphDensity (N:=N) (d:=d) (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (hm:∀ n,‖euclideanFermionValueCLM (N:=N) (d:=d) Ω (p n)‖^2=1)
    (B:ℝ) (hB:0≤B) (hE:∀ n,actualPureEnergy (N:=N) (d:=d) hw hf hC h (p n)≤B)
    (D:ℝ) (hD:∀ n,(∫ x,a n x^2)≤D) :
    ∃ v:V Ω,‖euclideanFermionValueCLM (N:=N) (d:=d) Ω v‖^2=1 ∧
      pureGraphDensity (N:=N) (d:=d) v=ᵐ[volume] (fun x=>a₀ x^2) ∧ actualPureEnergy hw hf hC h v≤B := by
  have hData:=physicalPure_energy_data (N:=N) (d:=d) hw hf hC h p
    a a₀ hMeas hMeas₀ hI hI₀ hρ hConv hm B hB hE
  have hFinal:=pureEnergyData_finalize (euclideanFermionValueCLM (N:=N) (d:=d) Ω) p
    (actualPureEnergy (N:=N) (d:=d) (Ω:=Ω) hw hf hC h) B hData
    (fun v=>‖euclideanFermionValueCLM (N:=N) (d:=d) Ω v‖^2=1 ∧
      pureGraphDensity (N:=N) (d:=d) v=ᵐ[volume] fun x=>a₀ x^2)
    (fun v φ hφ hT=>pureLimit_constraints (N:=N) (d:=d) p v φ hφ hT a a₀ hMeas hMeas₀ hI hI₀ hρ hConv hm D hD)
  obtain ⟨v,⟨hmV,hρV⟩,hEV⟩:=hFinal
  exact ⟨v,hmV,hρV,hEV⟩

#print axioms pureEnergy_density_closed
end GarrigueFull
