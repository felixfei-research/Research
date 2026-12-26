import ScottDerivedGradientGraph

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {κ:Type*} [Fintype κ]

/-- For the actual uncut tagged equation, derive all three strong
gradient limits, both cutoff graph limits, the *actual cutoff equation*,
and its force estimate. Only the uncut negative-Laplacian graph is
assumed, not an inner/outer cutoff graph, gradient convergence, or
uniform tagged force bound. -/
theorem actual_uniform_force_from_uncut_graph
    (U T A W:Space→V)(seq:ℕ→Space→V)(a b:Space→ℝ){Da Db C La L:ℝ}
    (ha:TagCutoff a Da)(hb:TagCutoff b Db)(hC:0≤C)(hLa:0≤La)(hL:0≤L)
    (hn:NestedDerivativeCutoffs a b)(hLaB:∀ x,|tagLaplacian a x|≤La)
    (hLb:∀ x,|tagLaplacian b x|≤L)
    (hLs:∀ x,x∉ball (0:Space) 4→tagLaplacian b x=0)
    (h:TagGraphApprox U T seq)
    (z:κ→ℝ)(c:κ→Space)(hz:∀ j,0≤z j)
    (hEq:∀ᵐ x ∂volume,T x+A x+W x=tagNuclearPotential z c x • U x)
    (hApos:∀ᵐ x ∂volume,0≤⟪U x,A x⟫_ℝ)
    (hWpos:∀ᵐ x ∂volume,0≤⟪U x,W x⟫_ℝ)
    (hCoulomb:(∑ j,z j)≤C ∨ ∀ x∈ball (0:Space) 4, |tagNuclearPotential z c x|≤C) :
    ∃ (P:Fin 3→Space→V) (Ta Tb:Space→V),
      TagGradientApprox P seq ∧
      TagGraphApprox (fun x=>a x • U x) Ta (fun n x=>a x • seq n x) ∧
      TagGraphApprox (fun x=>b x • U x) Tb (fun n x=>b x • seq n x) ∧
      Ta=tagCutoffNegLap U T P a ∧ Tb=tagCutoffNegLap U T P b ∧
      (∀ᵐ x ∂volume,Tb x+b x • A x+b x • W x=physicalInnerForce U b (tagNuclearPotential z c) P x) ∧
      (∫ x:Space,‖b x • U x‖^2)≤tagLocalMass U ∧
      MemLp (physicalInnerForce U b (tagNuclearPotential z c) P) 2 volume ∧
      (∫ x:Space,‖physicalInnerForce U b (tagNuclearPotential z c) P x‖^2)≤
        tagUniformForceCoeff C Da Db L*tagLocalMass U :=by
  obtain ⟨P,hP⟩:=actual_tag_gradient_exists U T seq h
  let Ta:=tagCutoffNegLap U T P a
  let Tb:=tagCutoffNegLap U T P b
  have hoa:TagGraphApprox (fun x=>a x • U x) Ta (fun n x=>a x • seq n x):=
    actual_cutoff_graph_approx U T seq P a ha hLa hLaB h hP
  have hob:TagGraphApprox (fun x=>b x • U x) Tb (fun n x=>b x • seq n x):=
    actual_cutoff_graph_approx U T seq P b hb hL hLb h hP
  have hEqb:=actual_inner_force_equation U T Tb A W (fun x=>b x • A x) (fun x=>b x • W x)
    seq P b (tagNuclearPotential z c) hb hL hLb h hob hP hEq (ae_of_all _ (fun _=>rfl)) (ae_of_all _ (fun _=>rfl))
  exact ⟨P,Ta,Tb,hP,hoa,hob,rfl,rfl,hEqb,actual_uniform_inner_force U T Ta Tb A W seq P a b
    ha hb hC hL hn hLb hLs h hoa hob hP z c hz hEq hApos hWpos hCoulomb⟩

end
end ScottFourier
#print axioms ScottFourier.actual_uniform_force_from_uncut_graph
