import ScottActualForceGraphData

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
variable {κ:Type*}[Fintype κ]
set_option maxHeartbeats 1000000

/-- Exact local cutoff force bound, with the actual cutoff equation,
three gradient limits and graph approximations obtained from the
actual free tag kinetic graph rather than supplied as hypotheses. -/
theorem actual_force_graph_local_cutoff (U O W:L)(z:κ→ℝ)(c:κ→Space 3)
    (hz:∀ j,0≤z j)
    (h:ActualForceGraphData U O W (ScottFourier.tagNuclearPotential z c))
    (a b:Space 3→ℝ){Da Db C La Lb:ℝ}
    (ha:ScottFourier.TagCutoff a Da)(hb:ScottFourier.TagCutoff b Db)
    (hC:0≤C)(hLa:0≤La)(hLb:0≤Lb)(hn:ScottFourier.NestedDerivativeCutoffs a b)
    (hLaB:∀ x,|ScottFourier.tagLaplacian a x|≤La)
    (hLbB:∀ x,|ScottFourier.tagLaplacian b x|≤Lb)
    (hLs:∀ x,x∉ball (0:Space 3) 4→ScottFourier.tagLaplacian b x=0)
    (hCoulomb:(∑ j,z j)≤C ∨ ∀ x∈ball (0:Space 3) 4,|ScottFourier.tagNuclearPotential z c x|≤C):
    ∃ (v:(B).domain) (seq:ℕ→Space 3→H)(P:Fin 3→Space 3→H)(Ta Tb:Space 3→H),
      (v:L)=U ∧
      ScottFourier.TagGradientApprox P seq ∧
      ScottFourier.TagGraphApprox (fun x=>a x • U x) Ta (fun n x=>a x • seq n x) ∧
      ScottFourier.TagGraphApprox (fun x=>b x • U x) Tb (fun n x=>b x • seq n x) ∧
      (∀ᵐ x ∂volume,Tb x+b x • O x+b x • W x=
        ScottFourier.physicalInnerForce U b (ScottFourier.tagNuclearPotential z c) P x) ∧
      (∫ x:Space 3,‖b x • U x‖^2)≤ScottFourier.tagLocalMass U ∧
      MemLp (ScottFourier.physicalInnerForce U b (ScottFourier.tagNuclearPotential z c) P) 2 volume ∧
      (∫ x:Space 3,‖ScottFourier.physicalInnerForce U b (ScottFourier.tagNuclearPotential z c) P x‖^2)≤
        ScottFourier.tagUniformForceCoeff C Da Db Lb*ScottFourier.tagLocalMass U:=by
  obtain ⟨v,hv,seq,hseq,hEq,hO,hW⟩:=h.witness
  obtain ⟨P,Ta,Tb,hP,hGa,hGb,_,_,hEqb,hMass,hF,hForce⟩:=
    ScottFourier.actual_uniform_force_from_uncut_graph U (B v) O W seq a b
      ha hb hC hLa hLb hn hLaB hLbB hLs hseq z c hz hEq hO hW hCoulomb
  exact ⟨v,seq,P,Ta,Tb,hv,hP,hGa,hGb,hEqb,hMass,hF,hForce⟩

end
end ScottKinetic
#print axioms ScottKinetic.actual_force_graph_local_cutoff
