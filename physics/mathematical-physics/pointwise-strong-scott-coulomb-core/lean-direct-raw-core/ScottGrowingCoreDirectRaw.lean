import ScottDirectRawPhysicalCell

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

def rawMassUniformCoeff (B A:ℝ):ℝ:=B+A*(innerCoeff+5)

theorem inner_raw_mass_budget {Z L κ δ B A:ℝ}(hZ:1≤Z)(hL:0<L)(hLen:L≤2*Z^((1:ℝ)/20))
    (hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)(hA:0≤A):
    B*L^(-(3:ℝ)/2)+A*innerRawError Z L κ δ≤rawMassUniformCoeff B A*L^(-(3:ℝ)/2):=by
  have hNorm:=actual_inner_raw_normalization hZ hL hδ (κ:=κ)
  have hBnd:=actual_inner_normalized_error_bound hZ hL hLen hκ
  have hZpow:Z^(-(1:ℝ)/12)≤1:=by
    rw [←Real.rpow_zero Z]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)
  have hC:=hNorm.trans (hBnd.trans (by simpa using mul_le_mul_of_nonneg_left hZpow innerCoeff_pos.le))
  let M:=L^(-(3:ℝ)/2)
  have hM:0≤M:=Real.rpow_nonneg hL.le _
  have hCancel:L^((3:ℝ)/2)*M=1:=by
    dsimp [M]
    rw [←Real.rpow_add hL]
    rw [show (3:ℝ)/2+(-(3:ℝ)/2)=0 by ring,Real.rpow_zero]
  have hRawBound:innerRawError Z L κ δ ≤ innerCoeff*M:=by
    calc
      _=(innerRawError Z L κ δ*L^((3:ℝ)/2))*M:=by rw [mul_assoc,hCancel,mul_one]
      _≤_:=mul_le_mul_of_nonneg_right hC hM
  have h:=mul_le_mul_of_nonneg_left hRawBound hA
  change B*M+A*innerRawError Z L κ δ≤rawMassUniformCoeff B A*M
  unfold rawMassUniformCoeff
  nlinarith [mul_nonneg hA hM]

theorem outer_raw_mass_budget {Z ℓ δ ε B A:ℝ}(hZ:1≤Z)(hδ:0≤δ)(hε:0<ε)
    (hℓlo:innerRadius Z≤ℓ)(hℓhi:ℓ≤coreRadius Z ε)(hA:0≤A):
    B+A*outerError Z ℓ δ≤rawMassUniformCoeff B A*1:=by
  have hBnd:=actual_outer_normalized_error_bound hZ hδ hε hℓlo hℓhi
  have hZpow (e:ℝ)(he:e≤0):Z^e≤1:=by
    rw [←Real.rpow_zero Z]
    exact Real.rpow_le_rpow_of_exponent_le hZ he
  have hFive:outerError Z ℓ δ≤5:=hBnd.trans (by linarith [hZpow (-ε/3) (by linarith),hZpow (-(1:ℝ)/40) (by norm_num)])
  have h:=mul_le_mul_of_nonneg_left hFive hA
  unfold rawMassUniformCoeff
  nlinarith [mul_nonneg hA innerCoeff_pos.le]

/-- Growing-core input at actual B4 signed-test scale. The local mass
bound and B1 error are no longer supplied: they follow from the raw
model mass and B4 error with the exact inner/outer scales. The actual
tag L¹ cutoff graph is also derived from the uncut L² graph. -/
structure GrowingCoreDirectRawInputs {ν:Type*}(rho:Space→ℝ)(model:ν→Space→ℝ)
    (nucleus:ν→Space)(Z ε κ δ c K A B:ℝ):Prop where
  innerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    dist p (nucleus m)≤ innerRadius Z→
      let L:=1+Z*dist p (nucleus m)
      let M:=L^(-(3:ℝ)/2)
      let d:=scaledDensity rho p (1/Z)
      let e:=scaledDensity (model m) p (1/Z)
      c*M≤e 0 ∧
      PhysicalDirectRawCell (V:=V) μ (ι:=ι) (ηn:=ηn) d e K M (B*M) (A*innerRawError Z L κ δ) (rawMassUniformCoeff B A) ∧
      TagDensityCell (H:=J) e K M
  outerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    innerRadius Z≤dist p (nucleus m)→
      let ℓ:=dist p (nucleus m)
      let d:=scaledDensity rho p (outerScale Z ℓ)
      let e:=scaledDensity (model m) p (outerScale Z ℓ) 0
      c≤e ∧ e≤spectralCellCoeff K ∧
      PhysicalDirectRawCell (V:=V) μ (ι:=ι) (ηn:=ηn) d (fun _=>e) K 1 B (A*outerError Z ℓ δ) (rawMassUniformCoeff B A)

theorem tag_inputs_from_direct_raw {ν:Type*}(rho:Space→ℝ)(model:ν→Space→ℝ)
    (nucleus:ν→Space){Z ε κ δ c K A B:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)
    (hδ:0≤δ)(hA:0≤A)
    (data:GrowingCoreDirectRawInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn)
      rho model nucleus Z ε κ δ c K A B):
    GrowingCoreTagInputs (H:=Lp V 2 μ) (J:=J) rho model nucleus Z ε κ δ c K A:=by
  constructor
  · intro m p hp hi
    obtain ⟨hlo,hρ,hm⟩:=data.innerCell m p hp hi
    obtain ⟨hL,hLen⟩:=inner_cell_length_bound hZ (dist_nonneg : 0 ≤ dist p (nucleus m)) hi
    have hM:0≤(1+Z*dist p (nucleus m))^(-(3:ℝ)/2):=Real.rpow_nonneg hL.le _
    have hBudget:=inner_raw_mass_budget (B:=B) hZ hL hLen hκ hδ hA
    have hCell:=physical_force_cell_from_direct_raw μ _ _ hM hBudget hρ
    have hErr:=direct_raw_cell_b1_error μ _ _ hρ
    exact ⟨hlo,tag_density_cell_from_hardy_force μ _ hCell,hm,hErr.1,hErr.2⟩
  · intro m p hp hi
    obtain ⟨hlo,hup,hρ⟩:=data.outerCell m p hp hi
    have hBudget:=outer_raw_mass_budget (B:=B) hZ hδ hε hi hp hA
    have hCell:=physical_force_cell_from_direct_raw μ _ _ zero_le_one hBudget hρ
    have hErr:=direct_raw_cell_b1_error μ _ _ hρ
    exact ⟨hlo,hup,tag_density_cell_from_hardy_force μ _ hCell,hErr.1,hErr.2⟩

theorem actual_growing_core_strong_scott_relative_direct_raw {ν:Type*}
    (rho:Space→ℝ)(model:ν→Space→ℝ)(nucleus:ν→Space)
    {Z ε κ δ c K A B:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreDirectRawInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn)
      rho model nucleus Z ε κ δ c K A B):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→
      |rho p/model m p-1|≤comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε):=
  actual_growing_core_strong_scott_relative_tag rho model nucleus hZ hε hκ hδ hc hK hA
    (tag_inputs_from_direct_raw μ rho model nucleus hZ hε hκ hδ hA.le data)

theorem actual_growing_core_positive_relative_direct_raw {ν:Type*}
    (rho:Space→ℝ)(model:ν→Space→ℝ)(nucleus:ν→Space)
    {Z ε κ δ c K A B:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreDirectRawInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn)
      rho model nucleus Z ε κ δ c K A B)
    (hsmall:comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε)<1):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→0<rho p:=
  actual_growing_core_positive_relative_tag rho model nucleus hZ hε hκ hδ hc hK hA
    (tag_inputs_from_direct_raw μ rho model nucleus hZ hε hκ hδ hA.le data) hsmall

end
end ScottFourier
#print axioms ScottFourier.actual_growing_core_strong_scott_relative_direct_raw
#print axioms ScottFourier.actual_growing_core_positive_relative_direct_raw
