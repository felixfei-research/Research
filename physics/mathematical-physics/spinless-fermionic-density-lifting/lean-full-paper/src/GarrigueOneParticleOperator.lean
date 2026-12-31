import GarrigueOneParticleSearch
import GarriguePurifiedGraphStrong
import GarriguePhysicalGraphNorm
import GarrigueColumnNormTransfer

set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ] [Nonempty κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin 1→E)
local notation "I" => (Fin 1×Fin (d+1))
local notation "R" => ActualNonnegativeH1Root d
local notation "V" => (complexFermionGraph (N:=0) (d:=d))
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "L" => Lp ℂ 2 (volume:Measure (PhysicalConfig d 0))
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

def oneParticleColumnSearchValues {Ω:Set E} (r:R Ω) : Set ℝ :=
  {e|∃ p:lp (fun _:κ=>V (actualPhysicalProductDomain 0 Ω)) 2,
    (∀ᵐ x:X ∂volume,r.val.1 x=‖(purifiedGraph (N:=0) (d:=d) p).1 x‖) ∧
    e=∑' j,physicalKinetic (N:=0) (d:=d) (p j)}

theorem oneParticleColumn_kinetic_eq {Ω:Set E} (p:lp (fun _:κ=>V (actualPhysicalProductDomain 0 Ω)) 2) :
    (∑' j,physicalKinetic (N:=0) (d:=d) (p j))=∑ i:I,‖(purifiedGraph (N:=0) (d:=d) p).2 i‖^2 := by
  calc
    _=columnProbeEnergy (complexFermionJetMap (N:=0) (d:=d) (actualPhysicalProductDomain 0 Ω)) p:=
      columnProbeEnergy_tsum _ p
    _=_:=by unfold columnProbeEnergy purifiedGraph;simp only [purifyColumns_norm]

theorem oneParticleColumn_search_eq {Ω:Set E} (hΩ:IsOpen Ω) (r:R Ω) :
    IsLeast (oneParticleColumnSearchValues (κ:=κ) r) (rootWeizsaecker r) := by
  let j:κ:=Classical.choice inferInstance
  let T:ℝ→L[ℝ] K:= (lp.singleContinuousLinearMap ℂ (fun _:κ=>ℂ) 2 j).restrictScalars ℝ |>.comp Complex.ofRealCLM
  let z:=actualGraphMap T r.val
  have hz:=actualGraphMap_H1 T r.property.1
  have hT (x:ℝ):‖T x‖=‖x‖ := by
    change ‖(lp.single 2 j (x:ℂ):K)‖=‖x‖
    simp
  have ha:∀ σ:Equiv.Perm (Fin 1),∀ᵐ x:X ∂volume,z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x := by
    intro σ
    have he:σ=Equiv.refl (Fin 1):=by apply Equiv.ext; intro i; exact Subsingleton.elim _ _
    subst σ
    filter_upwards [] with x
    rw [show actualPhysicalPermute (Equiv.refl (Fin 1)) x=x from by funext i; rfl]
    simp [actualRealPermutationSign]
  let p:=extractH1Columns (N:=0) (d:=d) z hz ha
  have hp:=extractH1Columns_purified z hz ha
  have hAmp:∀ᵐ x:X ∂volume,r.val.1 x=‖(purifiedGraph p).1 x‖ := by
    rw [hp]
    filter_upwards [T.coeFn_compLp r.val.1,r.property.2] with x hx hpos
    change r.val.1 x=‖T.compLp r.val.1 x‖
    rw [hx,hT,Real.norm_of_nonneg hpos]
  have hEnergy:(∑ i:I,‖z.2 i‖^2)=rootWeizsaecker r := by
    apply Finset.sum_congr rfl
    intro i _
    rw [←Lp_square_integral_real (z.2 i),←Lp_square_integral_real (r.val.2 i)]
    apply integral_congr_ae
    filter_upwards [T.coeFn_compLp (r.val.2 i)] with x hx
    change ‖T.compLp (r.val.2 i) x‖^2=‖r.val.2 i x‖^2
    rw [hx,hT]
  refine ⟨⟨p,hAmp,?_⟩,?_⟩
  · rw [oneParticleColumn_kinetic_eq,hp,hEnergy]
  · rintro e ⟨q,hq,rfl⟩
    rw [oneParticleColumn_kinetic_eq]
    exact oneParticle_weizsaecker_lower hΩ r (purifiedGraph q) (purifiedGraph_mem q) hq

#print axioms oneParticleColumn_kinetic_eq
#print axioms oneParticleColumn_search_eq
end GarrigueFull
