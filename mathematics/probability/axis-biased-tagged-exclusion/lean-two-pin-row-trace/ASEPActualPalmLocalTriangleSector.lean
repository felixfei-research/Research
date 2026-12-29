import ASEPActualPalmLocalCyclePathBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualTriangleSkewLp (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b c:Site) (g:GlobalCloudL2):GlobalCloudL2:=
    actualPureSkewConnectorLp ρ hρ hρ1 a b g+actualPureSkewConnectorLp ρ hρ hρ1 b c g+
      actualPureSkewConnectorLp ρ hρ hρ1 c a g

def actualTrianglePathSwapMass (a b c:Site) (g:GlobalCloudL2):ℝ:=
    ‖actualCloudPermutationLp (Equiv.swap a b) g-g‖^2+‖actualCloudPermutationLp (Equiv.swap b c) g-g‖^2

theorem actualTriangleSkewLpSector (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b c:Site)
    (hab:a≠b) (hbc:b≠c) (hac:a≠c) (u g:GlobalCloudL2):
    ‖inner ℂ u (actualTriangleSkewLp ρ hρ hρ1 a b c g)‖≤
      54*(actualLocalPermutationWordBound 3:ℝ)*Real.sqrt (actualTrianglePathSwapMass a b c u)*Real.sqrt (actualTrianglePathSwapMass a b c g):=by
  let S:Finset Site:={a,b,c}
  let v:Fin 3→Site:=fun i=>if i=0 then a else if i=1 then b else c
  let e:Fin 3≃Fin 3:=Equiv.addRight 1
  have hv:∀i,v i∈S:=by intro i;fin_cases i <;> simp [v,S]
  let r:=Real.sqrt (actualTrianglePathSwapMass a b c u)
  let s:=Real.sqrt (actualTrianglePathSwapMass a b c g)
  have hbnd (w:GlobalCloudL2):
      ‖actualCloudPermutationLp (Equiv.swap a b) w-w‖≤Real.sqrt (actualTrianglePathSwapMass a b c w) ∧
      ‖actualCloudPermutationLp (Equiv.swap b c) w-w‖≤Real.sqrt (actualTrianglePathSwapMass a b c w):=by
    constructor <;> apply (Real.le_sqrt (norm_nonneg _) (by unfold actualTrianglePathSwapMass;positivity)).mpr <;>
      unfold actualTrianglePathSwapMass <;> nlinarith [sq_nonneg ‖actualCloudPermutationLp (Equiv.swap a b) w-w‖,sq_nonneg ‖actualCloudPermutationLp (Equiv.swap b c) w-w‖]
  have hu:=actualTriangleLocalSwapControl u a b c hab hbc hac r (Real.sqrt_nonneg _) (hbnd u).1 (hbnd u).2
  have hg:=actualTriangleLocalSwapControl g a b c hab hbc hac s (Real.sqrt_nonneg _) (hbnd g).1 (hbnd g).2
  have H:=actualLocalCycleLpSectorFromSwaps ρ hρ hρ1 S v hv e u g (3*r) (3*s) (by dsimp [r];positivity) (by dsimp [s];positivity) hu hg
  have hS:S.card=3:=by simp [S,hab,hbc,hac]
  have hC:actualLocalCycleLp ρ hρ hρ1 v e g=actualTriangleSkewLp ρ hρ hρ1 a b c g:=by
    unfold actualLocalCycleLp actualTriangleSkewLp
    rw [Fin.sum_univ_three]
    rfl
  rw [hC,hS] at H
  norm_num at H
  convert H using 1
  unfold r s
  ring

#print axioms actualTriangleSkewLpSector
end
end ASEPTwoPin
