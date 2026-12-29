import ASEPActualPalmLocalTriangleSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualSquareLocalSwapControl (g:GlobalCloudL2) (a b c d:Site)
    (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (hcd:c≠d)
    (r:ℝ) (hr:0≤r)
    (h1:‖actualCloudPermutationLp (Equiv.swap a b) g-g‖≤r)
    (h2:‖actualCloudPermutationLp (Equiv.swap b c) g-g‖≤r)
    (h3:‖actualCloudPermutationLp (Equiv.swap c d) g-g‖≤r)
    (h4:‖actualCloudPermutationLp (Equiv.swap d a) g-g‖≤r):
    ∀x∈({a,b,c,d}:Finset Site),∀y∈({a,b,c,d}:Finset Site),
      ‖actualCloudPermutationLp (Equiv.swap x y) g-g‖≤3*r:=by
  have h5:=actualSwapLpNormTriangle g a b c hab hbc hac r hr h1 h2
  have h6:=actualSwapLpNormTriangle g b c d hbc hcd hbd r hr h2 h3
  intro x hx y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl
  all_goals first | rw [actualSwapLpNormSelf];positivity | exact h5 | exact h6 |
    exact (h1.trans (by linarith)) | exact (h2.trans (by linarith)) | exact (h3.trans (by linarith)) | exact (h4.trans (by linarith)) |
    rw [actualSwapLpNormSymm];first | exact h5 | exact h6 | exact (h1.trans (by linarith)) | exact (h2.trans (by linarith)) | exact (h3.trans (by linarith)) | exact (h4.trans (by linarith))

def actualPlaquetteSkewLp (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b c d:Site) (g:GlobalCloudL2):GlobalCloudL2:=
    actualPureSkewConnectorLp ρ hρ hρ1 a b g+actualPureSkewConnectorLp ρ hρ hρ1 b c g+
      actualPureSkewConnectorLp ρ hρ hρ1 c d g+actualPureSkewConnectorLp ρ hρ hρ1 d a g

def actualPlaquettePathSwapMass (a b c d:Site) (g:GlobalCloudL2):ℝ:=
    ‖actualCloudPermutationLp (Equiv.swap a b) g-g‖^2+‖actualCloudPermutationLp (Equiv.swap b c) g-g‖^2+
    ‖actualCloudPermutationLp (Equiv.swap c d) g-g‖^2+‖actualCloudPermutationLp (Equiv.swap d a) g-g‖^2

theorem actualPlaquetteSkewLpSector (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b c d:Site)
    (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (hcd:c≠d) (u g:GlobalCloudL2):
    ‖inner ℂ u (actualPlaquetteSkewLp ρ hρ hρ1 a b c d g)‖≤
      72*(actualLocalPermutationWordBound 4:ℝ)*Real.sqrt (actualPlaquettePathSwapMass a b c d u)*Real.sqrt (actualPlaquettePathSwapMass a b c d g):=by
  let S:Finset Site:={a,b,c,d}
  let v:Fin 4→Site:=fun i=>if i=0 then a else if i=1 then b else if i=2 then c else d
  let e:Fin 4≃Fin 4:=Equiv.addRight 1
  have hv:∀i,v i∈S:=by intro i;fin_cases i <;> simp [v,S]
  let r:=Real.sqrt (actualPlaquettePathSwapMass a b c d u)
  let s:=Real.sqrt (actualPlaquettePathSwapMass a b c d g)
  have hbnd (w:GlobalCloudL2):
      ‖actualCloudPermutationLp (Equiv.swap a b) w-w‖≤Real.sqrt (actualPlaquettePathSwapMass a b c d w) ∧
      ‖actualCloudPermutationLp (Equiv.swap b c) w-w‖≤Real.sqrt (actualPlaquettePathSwapMass a b c d w) ∧
      ‖actualCloudPermutationLp (Equiv.swap c d) w-w‖≤Real.sqrt (actualPlaquettePathSwapMass a b c d w) ∧
      ‖actualCloudPermutationLp (Equiv.swap d a) w-w‖≤Real.sqrt (actualPlaquettePathSwapMass a b c d w):=by
    refine ⟨?_,?_,?_,?_⟩ <;> apply (Real.le_sqrt (norm_nonneg _) (by unfold actualPlaquettePathSwapMass;positivity)).mpr <;>
      unfold actualPlaquettePathSwapMass <;> nlinarith [sq_nonneg ‖actualCloudPermutationLp (Equiv.swap a b) w-w‖,sq_nonneg ‖actualCloudPermutationLp (Equiv.swap b c) w-w‖,sq_nonneg ‖actualCloudPermutationLp (Equiv.swap c d) w-w‖,sq_nonneg ‖actualCloudPermutationLp (Equiv.swap d a) w-w‖]
  have hu:=actualSquareLocalSwapControl u a b c d hab hac had hbc hbd hcd r (Real.sqrt_nonneg _) (hbnd u).1 (hbnd u).2.1 (hbnd u).2.2.1 (hbnd u).2.2.2
  have hg:=actualSquareLocalSwapControl g a b c d hab hac had hbc hbd hcd s (Real.sqrt_nonneg _) (hbnd g).1 (hbnd g).2.1 (hbnd g).2.2.1 (hbnd g).2.2.2
  have H:=actualLocalCycleLpSectorFromSwaps ρ hρ hρ1 S v hv e u g (3*r) (3*s) (by dsimp [r];positivity) (by dsimp [s];positivity) hu hg
  have hS:S.card=4:=by simp [S,hab,hac,had,hbc,hbd,hcd]
  have hC:actualLocalCycleLp ρ hρ hρ1 v e g=actualPlaquetteSkewLp ρ hρ hρ1 a b c d g:=by
    unfold actualLocalCycleLp actualPlaquetteSkewLp
    rw [Fin.sum_univ_four]
    rfl
  rw [hC,hS] at H
  norm_num at H
  convert H using 1
  unfold r s
  ring

#print axioms actualPlaquetteSkewLpSector
end
end ASEPTwoPin
