import GarrigueCanonicalEnergyClosure
import GarriguePhysicalMixedLimitConstraints
import GarriguePhysicalGraphNorm

set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι κ:Type*} [Countable ι] [Countable κ] [DecidableEq κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "P" => PhysicalPoint d
local notation "L" => Lp ℂ 2 (volume:Measure (PhysicalConfig d N))
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

def physicalEnergyClosureData {Ω:Set X} (p:ℕ→lp (fun _:ι=>V Ω) 2) (F:lp (fun _:κ=>V Ω) 2→ℝ) (B:ℝ) : Prop :=
  ∃ q:ℕ→lp (fun _:κ=>V Ω) 2,∃ v:lp (fun _:κ=>V Ω) 2,∃ φ:ℕ→ℕ,
    StrictMono φ ∧ (∀ n,ensembleOperator (q n)=ensembleOperator (p n)) ∧
    Tendsto (fun n=>physicalGraphColumns (N:=N) (d:=d) (q (φ n))) atTop (𝓝 (physicalGraphColumns (N:=N) (d:=d) v)) ∧ F v≤B

theorem physicalMixed_graph_norm_bound {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (p:lp (fun _:ι=>V Ω) 2) (hm:‖physicalGraphColumns (N:=N) (d:=d) p‖^2=1)
    (B:ℝ) (hB:0≤B) (hE:actualMixedEnergy (N:=N) (d:=d) hw hf hC h p≤B) :
    ‖p‖≤Real.sqrt (1+B) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  calc
    ‖p‖^2=‖physicalGraphColumns (N:=N) (d:=d) p‖^2+(∑' j,physicalKinetic (N:=N) (d:=d) (p j)):=physicalColumnGraph_norm_decompose p
    _≤1+B:=add_le_add hm.le ((actualMixedEnergy_kinetic hw hf hC h p).trans hE)
    _=_:=(Real.sq_sqrt (by positivity:0≤1+B)).symm

theorem physicalMixed_energy_data {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C)
    (p:ℕ→lp (fun _:ι=>V Ω) 2) (a:ℕ→P→ℝ) (a₀:P→ℝ)
    (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,physicalColumnDensity (N:=N) (d:=d) (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (hm:∀ n,‖physicalGraphColumns (N:=N) (d:=d) (p n)‖^2=1)
    (B:ℝ) (hB:0≤B) (hE:∀ n,actualMixedEnergy (N:=N) (d:=d) hw hf hC h (p n)≤B)
    (b:HilbertBasis κ ℂ L) :
    physicalEnergyClosureData (κ:=κ) p (actualMixedEnergy (N:=N) (d:=d) (ι:=κ) (Ω:=Ω) hw hf hC h) B :=
  canonicalEnergy_closure (ι:=ι) (κ:=κ) (euclideanFermionValueCLM (N:=N) (d:=d) Ω) (euclideanFermionValueCLM_injective Ω)
    (actualEnergyProbes (N:=N) (d:=d) (Ω:=Ω) hw hf hC h) p (Real.sqrt (1+B)) (Real.sqrt_nonneg _)
    (physicalMixed_strong (N:=N) (d:=d) (ι:=ι) (κ:=κ) p a a₀ hMeas hMeas₀ hI hI₀ hρ hConv B
      (fun n=>(actualMixedEnergy_kinetic hw hf hC h (p n)).trans (hE n)) hm b
      (Real.sqrt (1+B)) (Real.sqrt_nonneg _) (fun n=>physicalMixed_graph_norm_bound hw hf hC h (p n) (hm n) B hB (hE n)))
    B hB hE

#print axioms physicalMixed_graph_norm_bound
#print axioms physicalMixed_energy_data
end GarrigueFull
