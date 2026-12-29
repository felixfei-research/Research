import ASEPActualPalmCountableChainMarginals
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def actualPalmChainNext (n:ℕ) (a:ActualPalmChainPath):ActualPalmConfig:=fun x=>a (n+1,x)

theorem actualPalmChainNextMeasurable (n:ℕ):Measurable (actualPalmChainNext n):=
  measurable_pi_lambda _ fun x=>measurable_pi_apply (n+1,x)

theorem actualPalmCountableChainNextJoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (n:ℕ):
    Measure.map (fun a:ActualPalmChainPath=>(actualPalmChainPathRestrict n a,actualPalmChainNext n a))
      (actualPalmCountableChainMeasure ρ hρ hρ1 p hp dt hdt)=
    (actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n).compProd
      ((actualPalmMarkovKernel ρ hρ hρ1 p hp (dt n) (hdt n)).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)):=by
  let f:=fun a:Fin (n+2)→ActualPalmConfig=>(Fin.init a,a (Fin.last (n+1)))
  have hf:Measurable f:=(measurable_pi_lambda (fun a:Fin (n+2)→ActualPalmConfig=>Fin.init a) fun i=>measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _)
  have he:(fun a:ActualPalmChainPath=>(actualPalmChainPathRestrict n a,actualPalmChainNext n a))=f∘actualPalmChainPathRestrict (n+1):=rfl
  rw [he,←Measure.map_map hf (actualPalmChainPathRestrictMeasurable (n+1)),actualPalmCountableChainPrefixLaw,
    actualPalmFiniteChainLaw,Measure.map_map hf (actualPalmFinSnocMeasurable (n+1))]
  have H:f∘(fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)=id:=by
    funext q
    unfold f
    change (Fin.init (Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2),Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2 (Fin.last (n+1)))=q
    rw [Fin.init_snoc,Fin.snoc_last]
  rw [H,Measure.map_id]

theorem actualPalmCountableChainMarkovEvents (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (n:ℕ) (A:Set (Fin (n+1)→ActualPalmConfig)) (hA:MeasurableSet A)
    (B:Set ActualPalmConfig) (hB:MeasurableSet B):
    actualPalmCountableChainMeasure ρ hρ hρ1 p hp dt hdt
      ((actualPalmChainPathRestrict n ⁻¹' A)∩(actualPalmChainNext n ⁻¹' B))=
    ∫⁻h in A,actualPalmTransitionMeasure ρ hρ hρ1 p hp (dt n) (hdt n) (h (Fin.last n)) B
      ∂actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n:=by
  let μ:=actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n
  haveI:IsProbabilityMeasure μ:=actualPalmFiniteChainProbability ρ hρ hρ1 p hp dt hdt n
  let K:=actualPalmMarkovKernel ρ hρ hρ1 p hp (dt n) (hdt n)
  let K':Kernel (Fin (n+1)→ActualPalmConfig) ActualPalmConfig:=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K':=inferInstance
  have hm:Measurable (fun a:ActualPalmChainPath=>(actualPalmChainPathRestrict n a,actualPalmChainNext n a)):=
    (actualPalmChainPathRestrictMeasurable n).prodMk (actualPalmChainNextMeasurable n)
  rw [←show (fun a:ActualPalmChainPath=>(actualPalmChainPathRestrict n a,actualPalmChainNext n a)) ⁻¹' (A×ˢB)=
      (actualPalmChainPathRestrict n ⁻¹' A)∩(actualPalmChainNext n ⁻¹' B) by rfl,
    ←Measure.map_apply hm (hA.prod hB),actualPalmCountableChainNextJoint]
  exact Measure.compProd_apply_prod hA hB

#print axioms actualPalmChainNextMeasurable
#print axioms actualPalmCountableChainNextJoint
#print axioms actualPalmCountableChainMarkovEvents
end
end ASEPTwoPin
