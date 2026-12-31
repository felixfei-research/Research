import GarrigueOneParticleWeizsaecker

set_option maxHeartbeats 1500000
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

def oneParticleSearchValues {Ω:Set E} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (r:R Ω) : Set ℝ :=
  {e|∃ z:ActualH1Ambient 0 d H,z∈actualH1ZeroSet (actualPhysicalProductDomain 0 Ω) ∧
    (∀ᵐ x:X ∂volume,r.val.1 x=‖z.1 x‖) ∧ e=∑ i:I,‖z.2 i‖^2}

theorem oneParticleSearchValues_exact {Ω:Set E} (hΩ:IsOpen Ω) {H:Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (r:R Ω) : IsLeast (oneParticleSearchValues (H:=H) r) (rootWeizsaecker r) := by
  obtain ⟨u,hu⟩:=exists_norm_eq H (by norm_num:0≤(1:ℝ))
  let L:ℝ→L[ℝ] H := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let z:=actualGraphMap L r.val
  have hL (t:ℝ):‖L t‖=‖t‖ := by
    change ‖t • u‖=‖t‖
    rw [norm_smul,hu,mul_one]
  have hv:∀ᵐ x:X ∂volume,r.val.1 x=‖z.1 x‖ := by
    filter_upwards [L.coeFn_compLp r.val.1,r.property.2] with x hx hpos
    change r.val.1 x=‖L.compLp r.val.1 x‖
    rw [hx,hL,Real.norm_of_nonneg hpos]
  have he:(∑ i:I,‖z.2 i‖^2)=rootWeizsaecker r := by
    apply Finset.sum_congr rfl
    intro i _
    rw [←Lp_square_integral_real (z.2 i),←Lp_square_integral_real (r.val.2 i)]
    apply integral_congr_ae
    filter_upwards [L.coeFn_compLp (r.val.2 i)] with x hx
    change ‖L.compLp (r.val.2 i) x‖^2=‖r.val.2 i x‖^2
    rw [hx,hL]
  refine ⟨⟨z,actualGraphMap_H1 L r.property.1,hv,he.symm⟩,?_⟩
  rintro e ⟨v,hvH,hvA,rfl⟩
  exact oneParticle_weizsaecker_lower hΩ r v hvH hvA

theorem oneParticleSearch_continuous {Ω:Set E} (hΩ:IsOpen Ω) {H:Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    Continuous (fun r:R Ω=>sInf (oneParticleSearchValues (H:=H) r)) := by
  have he:(fun r:R Ω=>sInf (oneParticleSearchValues (H:=H) r))=rootWeizsaecker:=funext fun r=>
    (oneParticleSearchValues_exact (H:=H) hΩ r).csInf_eq
  rw [he]
  exact rootWeizsaecker_continuous

#print axioms oneParticleSearchValues_exact
#print axioms oneParticleSearch_continuous
end GarrigueFull
