import ASEPActualPalmConstructedResolventDual
open Filter Topology Set Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmDegreeGraph (ρ:ℝ) (p:Fin 4→ℝ) (m:ℕ):Submodule ℂ (GlobalCloudL2×GlobalCloudL2) where
  carrier:={a|a∈actualPalmCylinderGraph ρ p ∧ actualDegreeAtMost m a.1}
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

theorem actualPalmDegreeGraphClosedSubset (ρ:ℝ) (p:Fin 4→ℝ) (m:ℕ):
    (actualPalmDegreeGraph ρ p m).topologicalClosure≤(actualPalmCylinderGraph ρ p).topologicalClosure:=by
  apply Submodule.topologicalClosure_minimal
  · intro a ha
    exact (actualPalmCylinderGraph ρ p).le_topologicalClosure ha.1
  · exact Submodule.isClosed_topologicalClosure _

theorem actualPalmDegreeGraphNormBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmDegreeGraph ρ p m).topologicalClosure):
    ‖a.2‖≤(26*((m+1:ℕ):ℝ)*(∑j:Fin 4,|p j|))*‖a.1‖:=by
  let C:=26*((m+1:ℕ):ℝ)*(∑j:Fin 4,|p j|)
  have hC:0≤C:=by unfold C;positivity
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|‖a.2‖≤C*‖a.1‖}
  have hclosed:IsClosed K:=isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)
  have hsub:(↑(actualPalmDegreeGraph ρ p m):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    have hqm:actualDegreeAtMost m q.1:=hq.2
    obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq.1
    have h:=actualPalmGeneratorLinearDegreeNormSq ρ hρ.le hρ1.le p V m g hG hqm
    rw [←actualPalmCylinderLpNormSq V g hG,←actualPalmCylinderLpNormSq _ _ (actualPalmCylinderGeneratorSupport ρ p V g hG)] at h
    change ‖actualPalmCylinderGeneratorLp ρ p V g hG‖≤C*‖actualPalmCylinderLp V g hG‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [mul_pow]
    exact h
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

#print axioms actualPalmDegreeGraphClosedSubset
#print axioms actualPalmDegreeGraphNormBound
end
end ASEPTwoPin
