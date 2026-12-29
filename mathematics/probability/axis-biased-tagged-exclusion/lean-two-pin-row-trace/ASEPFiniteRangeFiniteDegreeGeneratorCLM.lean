import ASEPFiniteRangeFullDegreeDomain
import ASEPActualPalmFiniteDegreeGeneratorCLM
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeDegreeGraphSecondUnique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure)
    (hb:b∈(asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure) (he:a.1=b.1):a.2=b.2:=by
  have h:=asepFiniteRangeDegreeGraphNormBound ρ hρ hρ1 S hS p hp hpos m (a-b) (Submodule.sub_mem _ ha hb)
  change ‖a.2-b.2‖≤_*‖a.1-b.1‖ at h
  rw [he,sub_self,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

def asepFiniteRangeFiniteDegreeGeneratorChoice (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (f:GlobalCloudL2) (hf:actualDegreeAtMost m f):GlobalCloudL2:=
  (Classical.choose (asepFiniteRangeDegreeGraphFirstRangeContains ρ hρ hρ1 S hS p hp hpos m f hf)).2

theorem asepFiniteRangeFiniteDegreeGeneratorChoiceGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (f:GlobalCloudL2) (hf:actualDegreeAtMost m f):
    (f,asepFiniteRangeFiniteDegreeGeneratorChoice ρ hρ hρ1 S hS p hp hpos m f hf)∈(asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure:=by
  have h:=Classical.choose_spec (asepFiniteRangeDegreeGraphFirstRangeContains ρ hρ hρ1 S hS p hp hpos m f hf)
  have heq:(f,asepFiniteRangeFiniteDegreeGeneratorChoice ρ hρ hρ1 S hS p hp hpos m f hf)=Classical.choose (asepFiniteRangeDegreeGraphFirstRangeContains ρ hρ hρ1 S hS p hp hpos m f hf):=Prod.ext h.2.symm rfl
  rw [heq]
  exact h.1

def asepFiniteRangeFiniteDegreeGeneratorLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2)
    (hK:∀f:K,actualDegreeAtMost m f.1):K→ₗ[ℂ] GlobalCloudL2 where
  toFun f:=asepFiniteRangeFiniteDegreeGeneratorChoice ρ hρ hρ1 S hS p hp hpos m f.1 (hK f)
  map_add' f g:=by
    have hF:=asepFiniteRangeFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 S hS p hp hpos m f.1 (hK f)
    have hG:=asepFiniteRangeFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 S hS p hp hpos m g.1 (hK g)
    have hFG:=asepFiniteRangeFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 S hS p hp hpos m (f+g).1 (hK (f+g))
    exact asepFiniteRangeDegreeGraphSecondUnique ρ hρ hρ1 S hS p hp hpos m _ _ hFG (Submodule.add_mem _ hF hG) rfl
  map_smul' c f:=by
    have hF:=asepFiniteRangeFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 S hS p hp hpos m f.1 (hK f)
    have hCF:=asepFiniteRangeFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 S hS p hp hpos m (c • f).1 (hK (c • f))
    exact asepFiniteRangeDegreeGraphSecondUnique ρ hρ hρ1 S hS p hp hpos m _ _ hCF (Submodule.smul_mem _ c hF) rfl

def asepFiniteRangeFiniteDegreeGeneratorCLM (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2)
    (hK:∀f:K,actualDegreeAtMost m f.1):K→L[ℂ] GlobalCloudL2:=
  (asepFiniteRangeFiniteDegreeGeneratorLinear ρ hρ hρ1 S hS p hp hpos m K hK).mkContinuous
    (26*((m+1:ℕ):ℝ)*(∑j∈S,|p j|)) (fun f=>asepFiniteRangeDegreeGraphNormBound ρ hρ hρ1 S hS p hp hpos m _
      (asepFiniteRangeFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 S hS p hp hpos m f.1 (hK f)))

theorem asepFiniteRangeFiniteDegreeGeneratorCLMGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2)
    (hK:∀f:K,actualDegreeAtMost m f.1) (f:K):
    (f.1,asepFiniteRangeFiniteDegreeGeneratorCLM ρ hρ hρ1 S hS p hp hpos m K hK f)∈
      (asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure:=
  asepFiniteRangeFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 S hS p hp hpos m f.1 (hK f)

#print axioms asepFiniteRangeDegreeGraphSecondUnique
#print axioms asepFiniteRangeFiniteDegreeGeneratorChoiceGraph
#print axioms asepFiniteRangeFiniteDegreeGeneratorCLMGraph
end
end ASEPTwoPin
