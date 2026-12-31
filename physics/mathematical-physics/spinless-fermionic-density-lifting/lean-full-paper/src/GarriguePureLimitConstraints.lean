import GarriguePureEnergyData

set_option maxHeartbeats 1100000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

theorem pureLimit_constraints {Ω:Set X} (p:ℕ→V Ω) (v:V Ω) (φ:ℕ→ℕ) (hφ:StrictMono φ)
    (hT:Tendsto (fun n=>euclideanFermionValueCLM (N:=N) (d:=d) Ω (p (φ n))) atTop (𝓝 (euclideanFermionValueCLM (N:=N) (d:=d) Ω v)))
    (a:ℕ→P→ℝ) (a₀:P→ℝ) (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,pureGraphDensity (N:=N) (d:=d) (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (hm:∀ n,‖euclideanFermionValueCLM (N:=N) (d:=d) Ω (p n)‖^2=1)
    (D:ℝ) (hD:∀ n,(∫ x,a n x^2)≤D) :
    ‖euclideanFermionValueCLM (N:=N) (d:=d) Ω v‖^2=1 ∧
      pureGraphDensity (N:=N) (d:=d) v=ᵐ[volume] (fun x=>a₀ x^2) := by
  refine ⟨tendsto_nhds_unique ((hT.norm.pow 2).congr fun n=>hm (φ n)) tendsto_const_nhds,?_⟩
  exact pureGraphDensity_limit (N:=N) (d:=d) (fun n=>p (φ n)) v hT
    (fun n=>a (φ n)) a₀ (fun n=>hMeas (φ n)) hMeas₀ (fun n=>hI (φ n)) hI₀
    (hConv.comp hφ.tendsto_atTop) (fun n=>hρ (φ n)) 1 D (fun n=>(hm (φ n)).le) (fun n=>hD (φ n))

#print axioms pureLimit_constraints
end GarrigueFull
