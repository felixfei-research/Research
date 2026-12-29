import ASEPActualPalmLocalCycleSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualSwapConjugation (a b c:Site) (hab:a≠b) (hbc:b≠c) (hac:a≠c):
    Equiv.swap a b*Equiv.swap b c*Equiv.swap a b=Equiv.swap a c:=by
  apply Equiv.ext
  intro z
  change Equiv.swap a b (Equiv.swap b c (Equiv.swap a b z))=Equiv.swap a c z
  by_cases ha:z=a
  · subst z;simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · by_cases hb:z=b
    · subst z;rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hab hac,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
    · by_cases hc:z=c
      · subst z;simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne,ha,hb,hc]

theorem actualSwapLpNormTriangle (g:GlobalCloudL2) (a b c:Site) (hab:a≠b) (hbc:b≠c) (hac:a≠c)
    (r:ℝ) (hr:0≤r)
    (h1:‖actualCloudPermutationLp (Equiv.swap a b) g-g‖≤r)
    (h2:‖actualCloudPermutationLp (Equiv.swap b c) g-g‖≤r):
    ‖actualCloudPermutationLp (Equiv.swap a c) g-g‖≤3*r:=by
  have he:([Equiv.swap a b,Equiv.swap b c,Equiv.swap a b]:List (Equiv.Perm Site)).prod=Equiv.swap a c:=by
    simp only [List.prod_cons,List.prod_nil,mul_one]
    rw [←mul_assoc,actualSwapConjugation a b c hab hbc hac]
  have hh:=actualCloudPermutationWordNorm [Equiv.swap a b,Equiv.swap b c,Equiv.swap a b] g r hr
    (fun d hd=>by simp only [List.mem_cons,List.not_mem_nil,or_false] at hd;rcases hd with rfl|rfl|rfl <;> assumption)
  rwa [he] at hh

theorem actualSwapLpNormSymm (g:GlobalCloudL2) (a b:Site):
    ‖actualCloudPermutationLp (Equiv.swap a b) g-g‖=‖actualCloudPermutationLp (Equiv.swap b a) g-g‖:=by rw [Equiv.swap_comm]

theorem actualSwapLpNormSelf (g:GlobalCloudL2) (a:Site):
    ‖actualCloudPermutationLp (Equiv.swap a a) g-g‖=0:=by
  have he:actualCloudPermutationLp (Equiv.swap a a) g=g:=by
    apply lp.ext;funext B
    change g (B.map (Equiv.swap a a).symm.toEmbedding)=g B
    simp
  rw [he,sub_self,norm_zero]

theorem actualTriangleLocalSwapControl (g:GlobalCloudL2) (a b c:Site) (hab:a≠b) (hbc:b≠c) (hac:a≠c)
    (r:ℝ) (hr:0≤r)
    (h1:‖actualCloudPermutationLp (Equiv.swap a b) g-g‖≤r)
    (h2:‖actualCloudPermutationLp (Equiv.swap b c) g-g‖≤r):
    ∀x∈({a,b,c}:Finset Site),∀y∈({a,b,c}:Finset Site),
      ‖actualCloudPermutationLp (Equiv.swap x y) g-g‖≤3*r:=by
  have h3:=actualSwapLpNormTriangle g a b c hab hbc hac r hr h1 h2
  intro x hx y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  all_goals first | rw [actualSwapLpNormSelf];positivity | exact h3 |
    exact (h1.trans (by linarith)) | exact (h2.trans (by linarith)) |
    rw [actualSwapLpNormSymm];first | exact h3 | exact (h1.trans (by linarith)) | exact (h2.trans (by linarith))

#print axioms actualSwapLpNormTriangle
#print axioms actualTriangleLocalSwapControl
end
end ASEPTwoPin
