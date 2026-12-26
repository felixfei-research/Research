import ScottPhysicalFourierBridge
import ScottSpectrumGrowingCore

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Topology BigOperators

variable {H J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

/-- Actual local Hilbert tag and weak negative Laplacian. The energy,
existence of smooth compactly supported graph approximations and
identification of the physical density's continuous representative are
explicit; no Fourier quantities or Hölder estimates are assumed. -/
structure TagDensityCell (d:Space→ℝ)(K M:ℝ) : Prop where
  witness : ∃ (G T:Space→H) (seq:ℕ→Space→H),
    Integrable G ∧ MemLp G 2 volume ∧ Integrable T ∧ MemLp T 2 volume ∧
    (∀ n,ContDiff ℝ 2 (seq n)) ∧ (∀ n,HasCompactSupport (seq n)) ∧
    Tendsto (fun n=>∫ x:Space,‖seq n x-G x‖) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ x:Space,‖negLap (seq n) x-T x‖) atTop (𝓝 0) ∧
    (∫ x:Space,‖G x‖^2)≤K*M ∧ (∫ x:Space,‖T x‖^2)≤K*M ∧
    ContinuousOn d (ball (0:Space) 1) ∧
    d=ᵐ[volume.restrict (ball (0:Space) 1)] (fun x=>‖G x‖^2)

theorem tag_spectral_density_cell (d:Space→ℝ){K M:ℝ}
    (data:TagDensityCell (H:=H) d K M) :
    SpectralDensityCell (E:=H) d K M :=by
  obtain ⟨G,T,seq,hG,hGL,hT,hTL,hC,hS,hErr,hLapErr,hEnergy,hLEnergy,hd,hRep⟩:=data.witness
  have hMult:=actual_weak_fourier_negLap G T seq hG hT hC hS hErr hLapErr
  obtain ⟨ha,hl,hm,hn,hInv⟩:=radian_actual_spectral_data G T hG hGL hT hTL hMult
  let A:=radianAmplitude (𝓕 G)
  have hScale:(radianScale^3)⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ radianScale_ge_one)
  have hRep' : G=ᵐ[volume.restrict (ball (0:Space) 1)] fourierSynthesis A :=
    hInv.filter_mono (ae_mono Measure.restrict_le_self)
  have hUnique:=actual_spectral_density_unique_rep A ha.1 (weighted_from_two_memLp A ha hl) G hRep'
  refine ⟨A,ha,hl,?_,?_,hUnique.2.2 d hd hRep⟩
  · rw [hm]
    exact (mul_le_of_le_one_left (integral_nonneg fun _=>sq_nonneg _) hScale).trans hEnergy
  · rw [hn]
    exact (mul_le_of_le_one_left (integral_nonneg fun _=>sq_nonneg _) hScale).trans hLEnergy

/-- All Fourier and pointwise regularity hypotheses of the earlier
interpolation stage are here reduced to physical local cut-off tags,
their negative Laplacians and the explicit graph approximation
condition. Original local integral errors and lower model bounds remain. -/
structure GrowingCoreTagInputs {ι:Type*}(rho:Space→ℝ)(model:ι→Space→ℝ)
    (nucleus:ι→Space)(Z ε κ δ c K A:ℝ) : Prop where
  innerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    dist p (nucleus m)≤ innerRadius Z→
      let L:=1+Z*dist p (nucleus m)
      let M:=L^(-(3:ℝ)/2)
      let d:=scaledDensity rho p (1/Z)
      let e:=scaledDensity (model m) p (1/Z)
      c*M≤e 0 ∧
      TagDensityCell (H:=H) d K M ∧
      TagDensityCell (H:=J) e K M ∧
      IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 1) ∧
      (∫ x in ball (0:Space) 1,|d x-e x|)≤A*innerRawError Z L κ δ
  outerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    innerRadius Z≤dist p (nucleus m)→
      let ℓ:=dist p (nucleus m)
      let d:=scaledDensity rho p (outerScale Z ℓ)
      let e:=scaledDensity (model m) p (outerScale Z ℓ) 0
      c≤e ∧ e≤spectralCellCoeff K ∧
      TagDensityCell (H:=H) d K 1 ∧
      IntegrableOn (fun x=>|d x-e|) (ball (0:Space) 1) ∧
      (∫ x in ball (0:Space) 1,|d x-e|)≤A*outerError Z ℓ δ

theorem spectrum_inputs_from_actual_tags {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ c K A:ℝ}
    (data:GrowingCoreTagInputs (H:=H) (J:=J) rho model nucleus Z ε κ δ c K A):
    GrowingCoreSpectrumInputs (E:=H) (F:=J) rho model nucleus Z ε κ δ c K A :=by
  constructor
  · intro m p hp hi
    obtain ⟨hlo,hρ,hm,hI,hErr⟩:=data.innerCell m p hp hi
    exact ⟨hlo,tag_spectral_density_cell _ hρ,tag_spectral_density_cell _ hm,hI,hErr⟩
  · intro m p hp hi
    obtain ⟨hlo,hup,hρ,hI,hErr⟩:=data.outerCell m p hp hi
    exact ⟨hlo,hup,tag_spectral_density_cell _ hρ,hI,hErr⟩

theorem actual_growing_core_strong_scott_relative_tag {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ c K A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreTagInputs (H:=H) (J:=J) rho model nucleus Z ε κ δ c K A):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→
      |rho p/model m p-1|≤comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε) :=
  actual_growing_core_strong_scott_relative_spectral rho model nucleus hZ hε hκ hδ hc hK hA
    (spectrum_inputs_from_actual_tags rho model nucleus data)

theorem actual_growing_core_positive_relative_tag {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ c K A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreTagInputs (H:=H) (J:=J) rho model nucleus Z ε κ δ c K A)
    (hsmall:comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε)<1):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→0<rho p :=
  actual_growing_core_positive_relative_spectral rho model nucleus hZ hε hκ hδ hc hK hA
    (spectrum_inputs_from_actual_tags rho model nucleus data) hsmall

end
end ScottFourier
#print axioms ScottFourier.tag_spectral_density_cell
#print axioms ScottFourier.spectrum_inputs_from_actual_tags
#print axioms ScottFourier.actual_growing_core_strong_scott_relative_tag
#print axioms ScottFourier.actual_growing_core_positive_relative_tag
