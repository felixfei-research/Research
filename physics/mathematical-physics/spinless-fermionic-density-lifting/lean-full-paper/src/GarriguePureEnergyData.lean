import GarriguePureEnergyDataGeneric
import GarriguePureDensityLimit
import GarriguePhysicalGraphNorm

set_option maxHeartbeats 1200000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

theorem physicalPure_graph_norm_bound {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (p:V Ω) (hm:‖euclideanFermionValueCLM (N:=N) (d:=d) Ω p‖^2=1)
    (B:ℝ) (hB:0≤B) (hE:actualPureEnergy (N:=N) (d:=d) hw hf hC h p≤B) :
    ‖p‖≤Real.sqrt (1+B) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  calc
    ‖p‖^2=‖euclideanFermionValueCLM (N:=N) (d:=d) Ω p‖^2+physicalKinetic (N:=N) (d:=d) p:=physicalGraph_norm_decompose p
    _≤1+B:=add_le_add hm.le ((actualPureEnergy_kinetic hw hf hC h p).trans hE)
    _=_:=(Real.sq_sqrt (by positivity:0≤1+B)).symm

theorem physicalPure_energy_data {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (p:ℕ→V Ω) (a:ℕ→P→ℝ) (a₀:P→ℝ)
    (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,pureGraphDensity (N:=N) (d:=d) (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (hm:∀ n,‖euclideanFermionValueCLM (N:=N) (d:=d) Ω (p n)‖^2=1)
    (B:ℝ) (hB:0≤B) (hE:∀ n,actualPureEnergy (N:=N) (d:=d) hw hf hC h (p n)≤B) :
    pureEnergyData (euclideanFermionValueCLM (N:=N) (d:=d) Ω) p (actualPureEnergy (N:=N) (d:=d) (Ω:=Ω) hw hf hC h) B :=
  pureEnergyData_of_compact (euclideanFermionValueCLM (N:=N) (d:=d) Ω)
    (euclideanFermionValueCLM_injective Ω) p (Real.sqrt (1+B)) (Real.sqrt_nonneg _)
    (fun n=>physicalPure_graph_norm_bound hw hf hC h (p n) (hm n) B hB (hE n))
    (actualEnergyProbes (N:=N) (d:=d) (Ω:=Ω) hw hf hC h) B hB hE
    (physicalPure_strong (N:=N) (d:=d) p a a₀ hMeas hMeas₀ hI hI₀ hρ hConv B hB
      (fun n=>(actualPureEnergy_kinetic hw hf hC h (p n)).trans (hE n)) hm)

#print axioms physicalPure_graph_norm_bound
#print axioms physicalPure_energy_data
end GarrigueFull
