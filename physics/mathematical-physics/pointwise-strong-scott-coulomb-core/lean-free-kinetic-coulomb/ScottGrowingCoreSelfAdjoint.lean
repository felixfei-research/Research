import ScottGrowingCoreDirectRaw
import ScottPhysicalSelfAdjointCell

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V J:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
variable {Ω:Type*} [MeasurableSpace Ω]
variable (μ:Measure Ω) [SFinite μ]
variable {ι ηn:Type*} [Fintype ι] [Fintype ηn]

/-- Growing-core input at actual B4 signed-test scale. The local mass
bound and B1 error are no longer supplied: they follow from the raw
model mass and B4 error with the exact inner/outer scales. The actual
tag L¹ cutoff graph and bounded-positive spectator truncations follow from
the uncut L² graph and the nonnegative self-adjoint spectator action. -/
structure GrowingCoreSelfAdjointInputs {ν:Type*}(rho:Space→ℝ)(model:ν→Space→ℝ)
    (nucleus:ν→Space)(Z ε κ δ c K A B:ℝ):Prop where
  innerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    dist p (nucleus m)≤ innerRadius Z→
      let L:=1+Z*dist p (nucleus m)
      let M:=L^(-(3:ℝ)/2)
      let d:=scaledDensity rho p (1/Z)
      let e:=scaledDensity (model m) p (1/Z)
      c*M≤e 0 ∧
      PhysicalDirectRawSelfAdjointCell (V:=V) μ (ι:=ι) (ηn:=ηn) d e K M (B*M) (A*innerRawError Z L κ δ) (rawMassUniformCoeff B A) ∧
      TagDensityCell (H:=J) e K M
  outerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    innerRadius Z≤dist p (nucleus m)→
      let ℓ:=dist p (nucleus m)
      let d:=scaledDensity rho p (outerScale Z ℓ)
      let e:=scaledDensity (model m) p (outerScale Z ℓ) 0
      c≤e ∧ e≤spectralCellCoeff K ∧
      PhysicalDirectRawSelfAdjointCell (V:=V) μ (ι:=ι) (ηn:=ηn) d (fun _=>e) K 1 B (A*outerError Z ℓ δ) (rawMassUniformCoeff B A)

theorem selfadjoint_inputs_to_direct_raw {ν:Type*}(rho:Space→ℝ)(model:ν→Space→ℝ)
    (nucleus:ν→Space){Z ε κ δ c K A B:ℝ}
    (data:GrowingCoreSelfAdjointInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn)
      rho model nucleus Z ε κ δ c K A B):
    GrowingCoreDirectRawInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn)
      rho model nucleus Z ε κ δ c K A B:=by
  constructor
  · intro m p hp hi
    obtain ⟨hlo,hρ,hm⟩:=data.innerCell m p hp hi
    exact ⟨hlo,physical_direct_raw_cell_from_selfadjoint μ _ _ hρ,hm⟩
  · intro m p hp hi
    obtain ⟨hlo,hup,hρ⟩:=data.outerCell m p hp hi
    exact ⟨hlo,hup,physical_direct_raw_cell_from_selfadjoint μ _ _ hρ⟩

theorem actual_growing_core_strong_scott_relative_selfadjoint {ν:Type*}
    (rho:Space→ℝ)(model:ν→Space→ℝ)(nucleus:ν→Space)
    {Z ε κ δ c K A B:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreSelfAdjointInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn)
      rho model nucleus Z ε κ δ c K A B):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→
      |rho p/model m p-1|≤comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε):=
  actual_growing_core_strong_scott_relative_direct_raw μ rho model nucleus hZ hε hκ hδ hc hK hA
    (selfadjoint_inputs_to_direct_raw μ rho model nucleus data)

theorem actual_growing_core_positive_relative_selfadjoint {ν:Type*}
    (rho:Space→ℝ)(model:ν→Space→ℝ)(nucleus:ν→Space)
    {Z ε κ δ c K A B:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreSelfAdjointInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn)
      rho model nucleus Z ε κ δ c K A B)
    (hsmall:comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε)<1):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→0<rho p:=
  actual_growing_core_positive_relative_direct_raw μ rho model nucleus hZ hε hκ hδ hc hK hA
    (selfadjoint_inputs_to_direct_raw μ rho model nucleus data) hsmall

end
end ScottFourier
#print axioms ScottFourier.actual_growing_core_strong_scott_relative_selfadjoint
#print axioms ScottFourier.actual_growing_core_positive_relative_selfadjoint
