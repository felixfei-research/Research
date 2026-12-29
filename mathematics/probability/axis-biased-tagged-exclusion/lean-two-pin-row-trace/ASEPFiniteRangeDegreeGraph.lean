import ASEPFiniteRangeGeneratorLinearDegreeNorm
import ASEPActualPalmDegreeGraph
open Filter Topology Set Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeDegreeGraph (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (m:ℕ):Submodule ℂ (GlobalCloudL2×GlobalCloudL2) where
  carrier:={a|a∈asepFiniteRangeCylinderGraph ρ S p ∧ actualDegreeAtMost m a.1}
  zero_mem':=⟨Submodule.zero_mem _,by intro B hB;rfl⟩
  add_mem':=by
    intro a b ha hb
    refine ⟨Submodule.add_mem _ ha.1 hb.1,?_⟩
    intro B hB
    change a.1 B+b.1 B=0
    rw [ha.2 B hB,hb.2 B hB,zero_add]
  smul_mem':=by
    intro c a ha
    refine ⟨Submodule.smul_mem _ _ ha.1,?_⟩
    intro B hB
    change c*a.1 B=0
    rw [ha.2 B hB,mul_zero]

theorem asepFiniteRangeDegreeGraphClosedSubset (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (m:ℕ):
    (asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ S p).topologicalClosure:=by
  apply Submodule.topologicalClosure_minimal
  · intro a ha
    exact (asepFiniteRangeCylinderGraph ρ S p).le_topologicalClosure ha.1
  · exact Submodule.isClosed_topologicalClosure _

theorem asepFiniteRangeDegreeGraphNormBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure):
    ‖a.2‖≤(26*((m+1:ℕ):ℝ)*(∑j∈S,|p j|))*‖a.1‖:=by
  let C:=26*((m+1:ℕ):ℝ)*(∑j∈S,|p j|)
  have hC:0≤C:=by unfold C;positivity
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|‖a.2‖≤C*‖a.1‖}
  have hclosed:IsClosed K:=isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)
  have hsub:(↑(asepFiniteRangeDegreeGraph ρ S p m):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    have hqm:actualDegreeAtMost m q.1:=hq.2
    obtain ⟨V,g,hG,rfl⟩:=asepFiniteRangeCylinderGraphExactPair ρ hρ hρ1 S hS p hp hpos q hq.1
    have h:=asepFiniteRangeGeneratorLinearDegreeNormSq ρ hρ.le hρ1.le S hS p V m g hG hqm
    rw [←actualPalmCylinderLpNormSq V g hG,←actualPalmCylinderLpNormSq _ _ (asepFiniteRangeCylinderGeneratorSupport ρ S p V g hG)] at h
    change ‖asepFiniteRangeCylinderGeneratorLp ρ S p V g hG‖≤C*‖actualPalmCylinderLp V g hG‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [mul_pow]
    exact h
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

#print axioms asepFiniteRangeDegreeGraphClosedSubset
#print axioms asepFiniteRangeDegreeGraphNormBound
end
end ASEPTwoPin
