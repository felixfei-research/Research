import ScottActualScaleRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ScottActual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

def scaledDensity (rho:Space→ℝ)(p:Space)(s:ℝ)(y:Space):ℝ:=
  s^3*rho (p+s • y)

def innerNormalizedDifference (rho model:Space→ℝ)(p:Space)(Z:ℝ)(y:Space):ℝ:=
  (scaledDensity rho p (1/Z) y-scaledDensity model p (1/Z) y)/
    scaledDensity model p (1/Z) 0

def outerNormalizedDifference (rho model:Space→ℝ)(p:Space)(Z ℓ:ℝ)(y:Space):ℝ:=
  (scaledDensity rho p (outerScale Z ℓ) y-scaledDensity model p (outerScale Z ℓ) 0)/
    scaledDensity model p (outerScale Z ℓ) 0

theorem actual_inner_center_ratio (rho model:Space→ℝ)(p:Space){Z:ℝ}
    (hZ:0<Z)(hm:0<model p):
    innerNormalizedDifference rho model p Z 0=rho p/model p-1 := by
  unfold innerNormalizedDifference scaledDensity
  simp only [smul_zero,add_zero]
  field_simp [ne_of_gt hZ,ne_of_gt hm]

theorem actual_outer_center_ratio (rho model:Space→ℝ)(p:Space){Z ℓ:ℝ}
    (hZ:0<Z)(hℓ:0<ℓ)(hm:0<model p):
    outerNormalizedDifference rho model p Z ℓ 0=rho p/model p-1 := by
  have hs:0<outerScale Z ℓ:=by unfold outerScale;exact Real.sqrt_pos.2 (div_pos hℓ hZ)
  unfold outerNormalizedDifference scaledDensity
  simp only [smul_zero,add_zero]
  field_simp [ne_of_gt hs,ne_of_gt hm]

/-- Real physical scaled cell, not a symbolic norm bound. In the
inner region the comparison is the local model density itself; in
the outer region it is its value at the actual center. The measure
is three-dimensional Lebesgue measure in both cases. -/
structure NormalizedCell (g:Space→ℝ)(C E:ℝ):Prop where
  centerBound:|g (0:Space)|≤C
  holder:∀ y∈ball (0:Space) 1,|g y-g 0|≤C*Real.sqrt (dist y 0)
  integrable:IntegrableOn (fun y=>|g y|) (ball (0:Space) 1)
  localError:(∫ y in ball (0:Space) 1,|g y|)≤E

def comparisonCoeff (C A:ℝ):ℝ:=
  ((128*C^6/unitVolume)*(A*max innerCoeff 5))^((1:ℝ)/7)

theorem comparisonCoeff_pos {C A:ℝ}(hC:0<C)(hA:0<A):0<comparisonCoeff C A:=by
  unfold comparisonCoeff
  have hv:=unitVolume_pos
  have hi:0<max innerCoeff 5:= (by norm_num : (0:ℝ)<5).trans_le (le_max_right _ _)
  positivity

theorem actual_local_rate_from_cell {g:Space→ℝ}{C A Z q E:ℝ}
    (hC:0<C)(hA:0<A)(hZ:0<Z)(cell:NormalizedCell g C E)
    (hE:E≤A*max innerCoeff 5*Z^(-7*q)):
    |g 0|≤comparisonCoeff C A*Z^(-q) := by
  let B:=A*max innerCoeff 5
  have hB:0<B:=by
    dsimp [B]
    exact mul_pos hA ((by norm_num : (0:ℝ)<5).trans_le (le_max_right _ _))
  have H:=(actual_pointwise_seventh_root g 0 hC
    (show 0≤B*Z^(-7*q) by positivity) cell.centerBound cell.holder cell.integrable
      (cell.localError.trans hE))
  unfold comparisonCoeff
  have hK:0≤128*C^6/unitVolume:=div_nonneg (by positivity) unitVolume_pos.le
  change |g 0|≤(128*C^6/unitVolume*B)^((1:ℝ)/7)*Z^(-q)
  have eq:(128*C^6/unitVolume*(B*Z^(-7*q)))^((1:ℝ)/7)=
      (128*C^6/unitVolume*B)^((1:ℝ)/7)*Z^(-q):=by
    rw [←mul_assoc,Real.mul_rpow (mul_nonneg hK hB.le) (Real.rpow_nonneg hZ.le _),
      ←Real.rpow_mul hZ.le]
    congr 2
    ring
  rwa [eq] at H

/-- Explicit remaining physical inputs for the growing-core comparison.
Inner estimate is the actual four-term normalized local Scott bound
from the sign test, including its distance dependence and κ slack.
Outer estimate is the actual optimized Ivrii TF term plus the model
and geometry remainders. The C^{0,1/2} estimate and positivity of the
model center are the inputs from local tagged-coordinate regularity
and the hydrogenic model. Uniform C,A do not depend on cell or nucleus.
No pointwise error conclusion or final exponent is assumed. -/
structure GrowingCoreLocalInputs {ι:Type*}(rho:Space→ℝ)(model:ι→Space→ℝ)
    (nucleus:ι→Space)(Z ε κ δ C A:ℝ):Prop where
  positiveModel:∀ m p,dist p (nucleus m)≤coreRadius Z ε→0<model m p
  innerCells:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    dist p (nucleus m)≤ innerRadius Z→
      NormalizedCell (innerNormalizedDifference rho (model m) p Z) C
        (A*innerError Z (1+Z*dist p (nucleus m)) κ)
  outerCells:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    innerRadius Z≤dist p (nucleus m)→
      NormalizedCell (outerNormalizedDifference rho (model m) p Z (dist p (nucleus m))) C
        (A*outerError Z (dist p (nucleus m)) δ)

/-- Actual pointwise relative density comparison uniformly over every
nucleus and the entire growing core, including its center. The endpoint
is expressed in physical coordinates and has exactly the stated η.
The physical local comparison and Hölder inputs are named explicitly
in GrowingCoreLocalInputs. -/
theorem actual_growing_core_strong_scott_relative_cells {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ C A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hC:0<C)(hA:0<A)(data:GrowingCoreLocalInputs rho model nucleus Z ε κ δ C A) :
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→
      |rho p/model m p-1|≤comparisonCoeff C A*Z^(-finalExponent ε) := by
  intro m p hp
  have hzp:0<Z:=zero_lt_one.trans_le hZ
  have hm:=data.positiveModel m p hp
  have hℓ:0≤dist p (nucleus m):=dist_nonneg
  by_cases hi:dist p (nucleus m)≤ innerRadius Z
  · have hLen:=inner_cell_length_bound hZ hℓ hi
    have hB:=inner_error_bound_at_final_exponent (ε:=ε) hZ hLen.1 hLen.2 hκ
    have hE:A*innerError Z (1+Z*dist p (nucleus m)) κ≤
        A*max innerCoeff 5*Z^(-7*finalExponent ε):=by
      calc
        _≤A*(innerCoeff*Z^(-7*finalExponent ε)):=mul_le_mul_of_nonneg_left hB hA.le
        _≤A*(max innerCoeff 5*Z^(-7*finalExponent ε)):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hA.le
        _=_:=by ring
    have H:=actual_local_rate_from_cell (q:=finalExponent ε) hC hA hzp (data.innerCells m p hp hi) hE
    rwa [actual_inner_center_ratio rho (model m) p hzp hm] at H
  · have hlo:innerRadius Z≤dist p (nucleus m):=(lt_of_not_ge hi).le
    have hℓp:0<dist p (nucleus m):=(Real.rpow_pos_of_pos hzp _).trans_le hlo
    have hB:=outer_error_bound_at_final_exponent hZ hδ hε hlo hp
    have hE:A*outerError Z (dist p (nucleus m)) δ≤A*max innerCoeff 5*Z^(-7*finalExponent ε):=by
      calc
        _≤A*(5*Z^(-7*finalExponent ε)):=mul_le_mul_of_nonneg_left hB hA.le
        _≤A*(max innerCoeff 5*Z^(-7*finalExponent ε)):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hA.le
        _=_:=by ring
    have H:=actual_local_rate_from_cell (q:=finalExponent ε) hC hA hzp (data.outerCells m p hp hlo) hE
    rwa [actual_outer_center_ratio rho (model m) p hzp hℓp hm] at H

/-- Strict physical density positivity follows at every point of the
same core once the derived comparison factor is below one. -/
theorem actual_growing_core_density_positive {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ C A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hC:0<C)(hA:0<A)(data:GrowingCoreLocalInputs rho model nucleus Z ε κ δ C A)
    (hsmall:comparisonCoeff C A*Z^(-finalExponent ε)<1) :
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→0<rho p := by
  intro m p hp
  have H:=actual_growing_core_strong_scott_relative_cells rho model nucleus hZ hε hκ hδ hC hA data m p hp
  have hM:=data.positiveModel m p hp
  have hR:0<rho p/model m p:=by
    have E:|rho p/model m p-1|<1:=H.trans_lt hsmall
    linarith [(abs_lt.mp E).1]
  exact (div_pos_iff_of_pos_right hM).mp hR

/-- A uniform eventual large-charge threshold, depending only on the
fixed cell constants and ε, makes the comparison factor below one. -/
theorem actual_scott_eventual_small_factor {ε C A:ℝ}(hε:0<ε):
    ∀ᶠ Z:ℝ in atTop,comparisonCoeff C A*Z^(-finalExponent ε)<1 := by
  have T:=tendsto_rpow_neg_atTop (finalExponent_pos hε)
  have H:Tendsto (fun Z:ℝ=>comparisonCoeff C A*Z^(-finalExponent ε)) atTop (𝓝 0):=by
    simpa using tendsto_const_nhds.mul T
  exact H.eventually (Iio_mem_nhds zero_lt_one)

end
end ScottActual
#print axioms ScottActual.actual_inner_center_ratio
#print axioms ScottActual.actual_outer_center_ratio
#print axioms ScottActual.actual_local_rate_from_cell
#print axioms ScottActual.actual_growing_core_strong_scott_relative_cells
#print axioms ScottActual.actual_growing_core_density_positive
#print axioms ScottActual.actual_scott_eventual_small_factor
