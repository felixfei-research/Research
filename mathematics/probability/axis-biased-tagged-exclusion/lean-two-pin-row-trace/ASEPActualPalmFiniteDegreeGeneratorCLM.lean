import ASEPActualPalmBallisticFiniteTestSymmetricStrip
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmDegreeGraphSecondUnique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmDegreeGraph ρ p m).topologicalClosure)
    (hb:b∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (he:a.1=b.1):a.2=b.2:=by
  have h:=actualPalmDegreeGraphNormBound ρ hρ hρ1 p hp hpos m (a-b) (Submodule.sub_mem _ ha hb)
  change ‖a.2-b.2‖≤_*‖a.1-b.1‖ at h
  rw [he,sub_self,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

def actualPalmFiniteDegreeGeneratorChoice (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (f:GlobalCloudL2) (hf:actualDegreeAtMost m f):GlobalCloudL2:=
  (Classical.choose (actualPalmDegreeGraphFirstRangeContains ρ hρ hρ1 p hp hpos m f hf)).2

theorem actualPalmFiniteDegreeGeneratorChoiceGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (f:GlobalCloudL2) (hf:actualDegreeAtMost m f):
    (f,actualPalmFiniteDegreeGeneratorChoice ρ hρ hρ1 p hp hpos m f hf)∈(actualPalmDegreeGraph ρ p m).topologicalClosure:=by
  have h:=Classical.choose_spec (actualPalmDegreeGraphFirstRangeContains ρ hρ hρ1 p hp hpos m f hf)
  have heq:(f,actualPalmFiniteDegreeGeneratorChoice ρ hρ hρ1 p hp hpos m f hf)=Classical.choose (actualPalmDegreeGraphFirstRangeContains ρ hρ hρ1 p hp hpos m f hf):=Prod.ext h.2.symm rfl
  rw [heq]
  exact h.1

def actualPalmFiniteDegreeGeneratorLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2)
    (hK:∀f:K,actualDegreeAtMost m f.1):K→ₗ[ℂ] GlobalCloudL2 where
  toFun f:=actualPalmFiniteDegreeGeneratorChoice ρ hρ hρ1 p hp hpos m f.1 (hK f)
  map_add' f g:=by
    have hF:=actualPalmFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 p hp hpos m f.1 (hK f)
    have hG:=actualPalmFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 p hp hpos m g.1 (hK g)
    have hFG:=actualPalmFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 p hp hpos m (f+g).1 (hK (f+g))
    exact actualPalmDegreeGraphSecondUnique ρ hρ hρ1 p hp hpos m _ _ hFG (Submodule.add_mem _ hF hG) rfl
  map_smul' c f:=by
    have hF:=actualPalmFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 p hp hpos m f.1 (hK f)
    have hCF:=actualPalmFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 p hp hpos m (c • f).1 (hK (c • f))
    exact actualPalmDegreeGraphSecondUnique ρ hρ hρ1 p hp hpos m _ _ hCF (Submodule.smul_mem _ c hF) rfl

def actualPalmFiniteDegreeGeneratorCLM (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2)
    (hK:∀f:K,actualDegreeAtMost m f.1):K→L[ℂ] GlobalCloudL2:=
  (actualPalmFiniteDegreeGeneratorLinear ρ hρ hρ1 p hp hpos m K hK).mkContinuous
    (26*((m+1:ℕ):ℝ)*(∑j:Fin 4,|p j|)) (fun f=>actualPalmDegreeGraphNormBound ρ hρ hρ1 p hp hpos m _
      (actualPalmFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 p hp hpos m f.1 (hK f)))

theorem actualPalmFiniteDegreeGeneratorCLMGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2)
    (hK:∀f:K,actualDegreeAtMost m f.1) (f:K):
    (f.1,actualPalmFiniteDegreeGeneratorCLM ρ hρ hρ1 p hp hpos m K hK f)∈
      (actualPalmDegreeGraph ρ p m).topologicalClosure:=
  actualPalmFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 p hp hpos m f.1 (hK f)

#print axioms actualPalmDegreeGraphSecondUnique
#print axioms actualPalmFiniteDegreeGeneratorChoiceGraph
#print axioms actualPalmFiniteDegreeGeneratorCLMGraph
end
end ASEPTwoPin
