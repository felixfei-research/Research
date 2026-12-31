import GarrigueActualNormKinetic
import GarrigueActualGraphCLM
import LiebActualH1PureFillerProperties

set_option maxHeartbeats 1800000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin 1→E)
local notation "R" => ActualNonnegativeH1Root d
local notation "I" => (Fin 1×Fin (d+1))

def rootWeizsaecker {Ω:Set E} (r:R Ω) : ℝ := ∑ i:I,‖r.val.2 i‖^2

theorem oneParticle_weizsaecker_lower {Ω:Set E} (hΩ:IsOpen Ω)
    {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (r:R Ω) (z:ActualH1Ambient 0 d H) (hz:z∈actualH1ZeroSet (actualPhysicalProductDomain 0 Ω))
    (h:∀ᵐ x:X ∂volume,r.val.1 x=‖z.1 x‖) :
    rootWeizsaecker r≤∑ i:I,‖z.2 i‖^2 :=
  actual_norm_graph_kinetic (actual_physical_product_domain_open Ω hΩ) z hz r.val r.property.1 h

def rootComplexGraph {Ω:Set E} (r:R Ω) : ActualH1Ambient 0 d ℂ :=
  actualGraphMap Complex.ofRealCLM r.val

theorem rootComplexGraph_mem {Ω:Set E} (r:R Ω) :
    rootComplexGraph r∈actualH1ZeroSet (actualPhysicalProductDomain 0 Ω) :=
  actualGraphMap_H1 _ r.property.1

theorem rootComplexGraph_amplitude {Ω:Set E} (r:R Ω) :
    ∀ᵐ x:X ∂volume,r.val.1 x=‖(rootComplexGraph r).1 x‖ := by
  have h:=Complex.ofRealCLM.coeFn_compLp r.val.1
  filter_upwards [h,r.property.2] with x hx hpos
  change r.val.1 x=‖Complex.ofRealCLM.compLp r.val.1 x‖
  rw [hx]
  simp [abs_of_nonneg hpos]

theorem rootComplexGraph_energy {Ω:Set E} (r:R Ω) :
    (∑ i:I,‖(rootComplexGraph r).2 i‖^2)=rootWeizsaecker r := by
  apply Finset.sum_congr rfl
  intro i _
  rw [←Lp_square_integral_real ((rootComplexGraph r).2 i),←Lp_square_integral_real (r.val.2 i)]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (r.val.2 i)] with x hx
  change ‖Complex.ofRealCLM.compLp (r.val.2 i) x‖^2=‖r.val.2 i x‖^2
  rw [hx]
  simp

theorem rootWeizsaecker_continuous {Ω:Set E} : Continuous (rootWeizsaecker (Ω:=Ω)) := by
  unfold rootWeizsaecker
  exact continuous_finset_sum _ fun i _=>
    (((continuous_apply i).comp continuous_snd).comp continuous_subtype_val).norm.pow 2

theorem oneParticle_weizsaecker_exact {Ω:Set E} (hΩ:IsOpen Ω) (r:R Ω)
    (hm:(∫ x,(r.val.1 x)^2)=1) :
    ∃ z:ActualH1Ambient 0 d ℂ,z∈actualH1ZeroSet (actualPhysicalProductDomain 0 Ω) ∧
      (∀ᵐ x:X ∂volume,r.val.1 x=‖z.1 x‖) ∧ (∫ x,‖z.1 x‖^2)=1 ∧
      (∑ i:I,‖z.2 i‖^2)=rootWeizsaecker r := by
  let z:=rootComplexGraph r
  have he:=rootComplexGraph_amplitude r
  refine ⟨z,rootComplexGraph_mem r,he,?_,rootComplexGraph_energy r⟩
  rw [←hm]
  exact integral_congr_ae (he.mono fun x hx=>congrArg (fun t:ℝ=>t^2) hx.symm)

#print axioms oneParticle_weizsaecker_lower
#print axioms oneParticle_weizsaecker_exact
#print axioms rootWeizsaecker_continuous
end GarrigueFull
