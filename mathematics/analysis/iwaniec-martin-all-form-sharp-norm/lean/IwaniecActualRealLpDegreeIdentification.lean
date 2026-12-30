import IwaniecActualRealLpIdentification
set_option maxHeartbeats 2700000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "U" => ActualExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local instance : InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W
variable (p:ℝ≥0∞) [Fact (1≤p)]
local notation "L" => Lp W p (volume:Measure V)
local notation "RL" => Lp U p (volume:Measure V)

def actualRealCoefficientDegreeLp (k:ℕ):Submodule ℝ RL :=
  (actualRealDegreeLp (n:=n) p k).comap (actualRealLpEmbed p).toLinearMap

theorem actual_real_coefficient_degree_mem_iff (k:ℕ) (f:RL) :
    f∈actualRealCoefficientDegreeLp p k ↔ ∀ᵐ x:V ∂volume,ActualExteriorDegree k (f x) :=
  actual_real_Lp_embed_degree_iff p k f

def actualRealLpDegreeIdentification (k:ℕ) :
    actualRealCoefficientDegreeLp (n:=n) p k≃ₗᵢ[ℝ]actualRealDegreeLp (n:=n) p k := by
  let D:=actualRealCoefficientDegreeLp (n:=n) p k
  let R:=actualRealDegreeLp (n:=n) p k
  let A:D→ₗᵢ[ℝ]R:=
    {toLinearMap:=((actualRealLpEmbed p).toLinearMap.comp D.subtype).codRestrict R (fun x=>x.property)
     norm_map':=fun x=>(actualRealLpEmbed p).norm_map (x:RL)}
  apply LinearIsometryEquiv.ofSurjective A
  intro y
  have hy:y.1∈actualRealLpSubmodule p:=(actual_real_Lp_mem_iff p _).mpr
    ((actual_real_degree_Lp_mem_iff p k (y:L)).mp y.property).2
  let x:=actualExteriorRealPartCLM.compLp (y:L)
  have he:actualRealLpEmbed p x=(y:L):=actual_real_Lp_embed_surj p (y:L) hy
  have hx:x∈D:=by
    change actualRealLpEmbed p x∈R
    rw [he]
    exact y.property
  refine ⟨⟨x,hx⟩,?_⟩
  apply Subtype.ext
  exact he

theorem actual_isometric_transport_norm {𝕜 E F:Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (e:E≃ₗᵢ[𝕜]F) (A:F→L[𝕜]F) :
    ‖e.symm.toLinearIsometry.toContinuousLinearMap.comp (A.comp e.toLinearIsometry.toContinuousLinearMap)‖=‖A‖ := by
  let B:=e.symm.toLinearIsometry.toContinuousLinearMap.comp (A.comp e.toLinearIsometry.toContinuousLinearMap)
  have h (x:E):‖B x‖=‖A (e x)‖:=e.symm.norm_map _
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound B (norm_nonneg A)
    intro x
    rw [h,←e.norm_map x]
    exact A.le_opNorm (e x)
  · apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B)
    intro y
    obtain ⟨x,rfl⟩:=e.surjective y
    rw [←h,e.norm_map]
    exact B.le_opNorm x

#print axioms IwaniecMartin.actualRealCoefficientDegreeLp
#print axioms IwaniecMartin.actual_real_coefficient_degree_mem_iff
#print axioms IwaniecMartin.actualRealLpDegreeIdentification
#print axioms IwaniecMartin.actual_isometric_transport_norm
end IwaniecMartin
