import ScottSpectrumPhysical

namespace ScottActual
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

theorem pair_spectral_raw_cell (d e:Space→ℝ){K M R:ℝ}(hK:0<K)(hM:0≤M)
    (hd:SpectralDensityCell (E:=E) d K M)(he:SpectralDensityCell (E:=F) e K M)
    (hInt:IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 1))
    (hErr:(∫ x in ball (0:Space) 1,|d x-e x|)≤R) :
    NormalizedCell (fun x=>d x-e x) (2*spectralCellCoeff K*M) R := by
  have D:=spectral_cell_density_holder d hK hM hd
  have H:=spectral_cell_density_holder e hK hM he
  refine ⟨?_,?_,hInt,hErr⟩
  · calc
      |d 0-e 0|≤|d 0|+|e 0|:=by
        rw [sub_eq_add_neg,←abs_neg (e 0)]
        exact abs_add_le _ _
      _=d 0+e 0:=by rw [abs_of_nonneg D.1.1,abs_of_nonneg H.1.1]
      _≤2*spectralCellCoeff K*M:=by linarith [D.1.2,H.1.2]
  · intro y hy
    change |d y-e y-(d 0-e 0)|≤_
    rw [show d y-e y-(d 0-e 0)=(d y-d 0)-(e y-e 0) by ring]
    calc
      |(d y-d 0)-(e y-e 0)|≤|d y-d 0|+|e y-e 0|:=by
        rw [sub_eq_add_neg,←abs_neg (e y-e 0)]
        exact abs_add_le _ _
      _≤(2*spectralCellCoeff K*M)*Real.sqrt (dist y 0):=
        by linarith [D.2 y hy,H.2 y hy]

theorem single_spectral_raw_cell (d:Space→ℝ){K M R e:ℝ}(hK:0<K)(hM:0≤M)
    (hd:SpectralDensityCell (E:=E) d K M)(he0:0≤e)(he:e≤spectralCellCoeff K*M)
    (hInt:IntegrableOn (fun x=>|d x-e|) (ball (0:Space) 1))
    (hErr:(∫ x in ball (0:Space) 1,|d x-e|)≤R) :
    NormalizedCell (fun x=>d x-e) (2*spectralCellCoeff K*M) R := by
  have D:=spectral_cell_density_holder d hK hM hd
  have hC:= (spectralCellCoeff_pos hK).le
  refine ⟨?_,?_,hInt,hErr⟩
  · calc
      |d 0-e|≤|d 0|+|e|:=by
        rw [sub_eq_add_neg,←abs_neg e]
        exact abs_add_le _ _
      _=d 0+e:=by rw [abs_of_nonneg D.1.1,abs_of_nonneg he0]
      _≤2*spectralCellCoeff K*M:=by linarith [D.1.2,he]
  · intro y hy
    change |d y-e-(d 0-e)|≤_
    rw [show d y-e-(d 0-e)=d y-d 0 by ring]
    exact (D.2 y hy).trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC hM]) (Real.sqrt_nonneg _))

/-- Raw physical input with local Fourier spectra instead of an assumed
Hölder bound. In each cell one needs the actual density synthesis
representation, spectral L² and second-multiplier L² bounds, the model
center estimates, and the original local L¹ error. No Hölder estimate
or final pointwise relative error is included as an input. -/
structure GrowingCoreSpectrumInputs {ι:Type*}(rho:Space→ℝ)(model:ι→Space→ℝ)
    (nucleus:ι→Space)(Z ε κ δ c K A:ℝ) : Prop where
  innerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    dist p (nucleus m)≤ innerRadius Z→
      let L:=1+Z*dist p (nucleus m)
      let M:=L^(-(3:ℝ)/2)
      let d:=scaledDensity rho p (1/Z)
      let e:=scaledDensity (model m) p (1/Z)
      c*M≤e 0 ∧
      SpectralDensityCell (E:=E) d K M ∧
      SpectralDensityCell (E:=F) e K M ∧
      IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 1) ∧
      (∫ x in ball (0:Space) 1,|d x-e x|)≤A*innerRawError Z L κ δ
  outerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    innerRadius Z≤dist p (nucleus m)→
      let ℓ:=dist p (nucleus m)
      let d:=scaledDensity rho p (outerScale Z ℓ)
      let e:=scaledDensity (model m) p (outerScale Z ℓ) 0
      c≤e ∧ e≤spectralCellCoeff K ∧
      SpectralDensityCell (E:=E) d K 1 ∧
      IntegrableOn (fun x=>|d x-e|) (ball (0:Space) 1) ∧
      (∫ x in ball (0:Space) 1,|d x-e|)≤A*outerError Z ℓ δ

theorem actual_raw_inputs_from_spectrum {ι:Type*} (rho:Space→ℝ)
    (model:ι→Space→ℝ)(nucleus:ι→Space){Z ε κ δ c K A:ℝ}
    (hZ:1≤Z)(hc:0<c)(hK:0<K)
    (data:GrowingCoreSpectrumInputs (E:=E) (F:=F) rho model nucleus Z ε κ δ c K A) :
    GrowingCoreRawPhysicalInputs rho model nucleus Z ε κ δ c (2*spectralCellCoeff K) A := by
  refine ⟨?_,?_⟩
  · intro m p hp hi
    have D:=data.innerCell m p hp hi
    dsimp at D ⊢
    obtain ⟨hlo,hρ,hm,hI,hErr⟩:=D
    refine ⟨hlo,?_⟩
    have hM:0≤(1+Z*dist p (nucleus m))^(-(3:ℝ)/2):=by
      exact Real.rpow_nonneg (by positivity) _
    exact pair_spectral_raw_cell _ _ hK hM hρ hm hI hErr
  · intro m p hp hi
    obtain ⟨hlo,hup,hρ,hI,hErr⟩:=data.outerCell m p hp hi
    refine ⟨hlo,?_⟩
    have H:=single_spectral_raw_cell _ hK (by norm_num :0≤(1:ℝ)) hρ
      (hc.le.trans hlo) (by simpa using hup) hI hErr
    simpa [outerRawDifference] using H

theorem actual_growing_core_strong_scott_relative_spectral {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ c K A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreSpectrumInputs (E:=E) (F:=F) rho model nucleus Z ε κ δ c K A) :
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→
      |rho p/model m p-1|≤comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε) :=
  actual_growing_core_strong_scott_relative_raw rho model nucleus hZ hε hκ hδ hc
    (mul_pos (by norm_num) (spectralCellCoeff_pos hK)) hA
    (actual_raw_inputs_from_spectrum rho model nucleus hZ hc hK data)

theorem actual_growing_core_positive_relative_spectral {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ c K A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreSpectrumInputs (E:=E) (F:=F) rho model nucleus Z ε κ δ c K A)
    (hsmall:comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε)<1) :
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→0<rho p :=
  actual_growing_core_positive_relative_raw rho model nucleus hZ hε hκ hδ hc
    (mul_pos (by norm_num) (spectralCellCoeff_pos hK)) hA
    (actual_raw_inputs_from_spectrum rho model nucleus hZ hc hK data) hsmall

end
end ScottActual
#print axioms ScottActual.pair_spectral_raw_cell
#print axioms ScottActual.single_spectral_raw_cell
#print axioms ScottActual.actual_raw_inputs_from_spectrum
#print axioms ScottActual.actual_growing_core_strong_scott_relative_spectral
#print axioms ScottActual.actual_growing_core_positive_relative_spectral
