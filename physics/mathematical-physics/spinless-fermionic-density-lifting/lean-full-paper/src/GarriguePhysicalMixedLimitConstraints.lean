import GarriguePhysicalMixedStrong
import GarriguePhysicalCovariance

set_option maxHeartbeats 1400000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι κ:Type*} [Countable ι] [Countable κ] [DecidableEq κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "V" => (complexFermionGraph (N:=N) (d:=d))
local notation "L" => Lp ℂ 2 (volume:Measure Y)

theorem physicalMixed_limit_constraints {Ω:Set X} (p:ℕ→lp (fun _:ι=>V Ω) 2)
    (q:ℕ→lp (fun _:κ=>V Ω) 2) (v:lp (fun _:κ=>V Ω) 2) (φ:ℕ→ℕ) (hφ:StrictMono φ)
    (hCov:∀ n,ensembleOperator (q n)=ensembleOperator (p n))
    (hT:Tendsto (fun n=>physicalGraphColumns (N:=N) (d:=d) (q (φ n))) atTop (𝓝 (physicalGraphColumns (N:=N) (d:=d) v)))
    (a:ℕ→P→ℝ) (a₀:P→ℝ) (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,physicalColumnDensity (N:=N) (d:=d) (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (hm:∀ n,‖physicalGraphColumns (N:=N) (d:=d) (p n)‖^2=1)
    (B:ℝ) (hB:∀ n,(∫ x,a n x^2)≤B) :
    ‖physicalGraphColumns (N:=N) (d:=d) v‖^2=1 ∧
      physicalColumnDensity (N:=N) (d:=d) v=ᵐ[volume] fun x=>a₀ x^2 := by
  classical
  have hqm n:‖physicalGraphColumns (N:=N) (d:=d) (q n)‖^2=1 :=
    (physicalGraphColumns_mass_covariance (q n) (p n) (hCov n)).trans (hm n)
  have hvMass:‖physicalGraphColumns (N:=N) (d:=d) v‖^2=1 :=
    tendsto_nhds_unique ((hT.norm.pow 2).congr fun n=>hqm (φ n)) tendsto_const_nhds
  have hqρ n:physicalColumnDensity (N:=N) (d:=d) (q n)=ᵐ[volume] fun x=>a n x^2 :=
    (physicalGraphColumns_covariance_density (q n) (p n) (physicalGraphColumns_covariance_push (q n) (p n) (hCov n))).trans (hρ n)
  refine ⟨hvMass,?_⟩
  exact physicalColumnDensity_limit (fun n=>physicalGraphColumns (N:=N) (d:=d) (q (φ n))) (physicalGraphColumns (N:=N) (d:=d) v) hT
    (fun n=>a (φ n)) a₀ (fun n=>hMeas (φ n)) hMeas₀ (fun n=>hI (φ n)) hI₀
    (hConv.comp hφ.tendsto_atTop) (fun n=>hqρ (φ n)) 1 B (fun n=>(hqm (φ n)).le) (fun n=>hB (φ n))

#print axioms physicalMixed_limit_constraints
end GarrigueFull
