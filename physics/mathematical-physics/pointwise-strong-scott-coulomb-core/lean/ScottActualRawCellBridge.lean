import ScottActualGrowingCore

namespace ScottActual
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

def innerRawError (Z L κ δ:ℝ):ℝ:=
  Z^(-(1:ℝ)/6-δ/2+κ/2)*L^(-(1:ℝ)/4)+
  Z^(-1+κ/2)*L^((3:ℝ)/2)+
  Z^(-(1:ℝ)/3-δ+κ)*L^((3:ℝ)/2)+
  Z^(-1+κ)*L^(3:ℝ)

/-- Actual normalization of the four local Scott test-error terms by
L^{-3/2}. The favorable nonnegative separation exponent δ is discarded
only in the upper bound. -/
theorem actual_inner_raw_normalization {Z L κ δ:ℝ}(hZ:1≤Z)(hL:0<L)(hδ:0≤δ):
    innerRawError Z L κ δ*L^((3:ℝ)/2)≤ innerError Z L κ:=by
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have H(a b:ℝ): Z^a*L^b*L^((3:ℝ)/2)=Z^a*L^(b+3/2):=by
    rw [mul_assoc,←Real.rpow_add hL]
  have E₁:=Real.rpow_le_rpow_of_exponent_le hZ
    (show -(1:ℝ)/6-δ/2+κ/2≤-(1:ℝ)/6+κ/2 by linarith)
  have E₃:=Real.rpow_le_rpow_of_exponent_le hZ
    (show -(1:ℝ)/3-δ+κ≤-(1:ℝ)/3+κ by linarith)
  unfold innerRawError innerError
  rw [add_mul,add_mul,add_mul,H,H,H,H]
  have heq₁:-(1:ℝ)/4+3/2=5/4:=by norm_num
  have heq₂:(3:ℝ)/2+3/2=3:=by norm_num
  have heq₄:(3:ℝ)+3/2=9/2:=by norm_num
  rw [heq₁,heq₂,heq₄]
  have I₁:=mul_le_mul_of_nonneg_right E₁ (Real.rpow_nonneg hL.le ((5:ℝ)/4))
  have I₃:=mul_le_mul_of_nonneg_right E₃ (Real.rpow_nonneg hL.le (3:ℝ))
  linarith only [I₁,I₃]

theorem normalized_cell_abs_eq (g:Space→ℝ){d:ℝ}(hd:0<d):
    (fun y=>|g y/d|)=fun y=>d⁻¹*|g y| := by
  funext y
  rw [abs_div,abs_of_pos hd]
  ring

theorem normalized_cell_integrable {g:Space→ℝ}{d:ℝ}(hd:0<d)
    (hi:IntegrableOn (fun y=>|g y|) (ball (0:Space) 1)):
    IntegrableOn (fun y=>|g y/d|) (ball (0:Space) 1):=by
  rw [normalized_cell_abs_eq g hd]
  exact hi.const_mul _

theorem normalized_cell_integral {g:Space→ℝ}{c k d E:ℝ}(hc:0<c)(hk:0<k)(hd:c*k≤d)
    (h: (∫ y in ball (0:Space) 1,|g y|)≤E):
    (∫ y in ball (0:Space) 1,|g y/d|)≤E/(c*k):=by
  have hdp:0<d:=(mul_pos hc hk).trans_le hd
  rw [normalized_cell_abs_eq g hdp,integral_const_mul]
  have he:0≤E:=(integral_nonneg (fun y=>abs_nonneg (g y))).trans h
  have hinv:d⁻¹≤(c*k)⁻¹:=inv_anti₀ (mul_pos hc hk) hd
  calc
    _≤d⁻¹*E:=mul_le_mul_of_nonneg_left h (by positivity)
    _≤(c*k)⁻¹*E:=mul_le_mul_of_nonneg_right hinv he
    _=_:=by ring

theorem normalized_cell_constant {C c k d:ℝ}(hC:0<C)(hc:0<c)(hd:c*k≤d):
    C*k≤(C/c)*d:=by
  calc
    C*k=(C/c)*(c*k):=by field_simp [ne_of_gt hc]
    _≤_:=mul_le_mul_of_nonneg_left hd (by positivity)

theorem normalized_cell_center {g:Space→ℝ}{C c k d:ℝ}(hC:0<C)
    (hc:0<c)(hk:0<k)(hd:c*k≤d)(h:|g 0|≤C*k):
    |g 0/d|≤C/c:=by
  have hdp:0<d:=(mul_pos hc hk).trans_le hd
  rw [abs_div,abs_of_pos hdp]
  exact (div_le_iff₀ hdp).mpr (h.trans (normalized_cell_constant hC hc hd))

theorem normalized_cell_holder {g:Space→ℝ}{C c k d:ℝ}(hC:0<C)(hc:0<c)(hk:0<k)
    (hd:c*k≤d)(h:∀ y∈ball (0:Space) 1,|g y-g 0|≤(C*k)*Real.sqrt (dist y 0)):
    ∀ y∈ball (0:Space) 1,|g y/d-g 0/d|≤(C/c)*Real.sqrt (dist y 0):=by
  intro y hy
  have hdp:0<d:=(mul_pos hc hk).trans_le hd
  have hD:=normalized_cell_constant hC hc hd
  rw [←sub_div,abs_div,abs_of_pos hdp]
  apply (div_le_iff₀ hdp).mpr
  calc
    _≤(C*k)*Real.sqrt (dist y 0):=h y hy
    _≤((C/c)*d)*Real.sqrt (dist y 0):=
      mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _)
    _=_:=by ring

/-- Division of an actual cell and its Lebesgue mass by a positive
model value bounded below by c*k. -/
theorem actual_cell_normalize {g:Space→ℝ}{C E c k d:ℝ}(hC:0<C)
    (hc:0<c)(hk:0<k)(hd:c*k≤d)(raw:NormalizedCell g (C*k) E):
    NormalizedCell (fun y=>g y/d) (C/c) (E/(c*k)) := by
  have hdp:0<d:=(mul_pos hc hk).trans_le hd
  exact ⟨normalized_cell_center hC hc hk hd raw.centerBound,
    normalized_cell_holder hC hc hk hd raw.holder,
    normalized_cell_integrable hdp raw.integrable,
    normalized_cell_integral hc hk hd raw.localError⟩

/-- Actual local unnormalized difference used in the inner nuclear
coordinate. -/
def innerRawDifference (rho model:Space→ℝ)(p:Space)(Z:ℝ)(y:Space):ℝ:=
  scaledDensity rho p (1/Z) y-scaledDensity model p (1/Z) y

def outerRawDifference (rho model:Space→ℝ)(p:Space)(Z ℓ:ℝ)(y:Space):ℝ:=
  scaledDensity rho p (outerScale Z ℓ) y-scaledDensity model p (outerScale Z ℓ) 0

/-- External physical local inputs before any relative normalization:
the actual model center lower estimate, local tagged-coordinate
Hölder and boundedness estimate for the scaled density difference,
and the unnormalized local Scott or TF-model L¹ test estimate.
The theorem below discharges normalization, exact optimization and
exponents, actual ball interpolation and uniform pointwise positivity.
The actual Schrödinger/TF estimate and Hilbert-valued Fourier local
regularity are not being assumed as kernel-verified. -/
structure GrowingCoreRawPhysicalInputs {ι:Type*}(rho:Space→ℝ)(model:ι→Space→ℝ)
    (nucleus:ι→Space)(Z ε κ δ c C A:ℝ):Prop where
  innerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    dist p (nucleus m)≤ innerRadius Z→
      let L:=1+Z*dist p (nucleus m)
      c*L^(-(3:ℝ)/2)≤scaledDensity (model m) p (1/Z) 0 ∧
      NormalizedCell (innerRawDifference rho (model m) p Z)
        (C*L^(-(3:ℝ)/2)) (A*innerRawError Z L κ δ)
  outerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    innerRadius Z≤dist p (nucleus m)→
      c≤scaledDensity (model m) p (outerScale Z (dist p (nucleus m))) 0 ∧
      NormalizedCell (outerRawDifference rho (model m) p Z (dist p (nucleus m)))
        C (A*outerError Z (dist p (nucleus m)) δ)

theorem actual_positive_of_scaled_center {model:Space→ℝ}{p:Space}{s:ℝ}
    (hs:0<s)(hd:0<scaledDensity model p s 0):0<model p:=by
  unfold scaledDensity at hd
  simp only [smul_zero,add_zero] at hd
  exact (mul_pos_iff_of_pos_left (pow_pos hs 3)).mp hd

theorem actual_raw_cells_give_normalized {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ c C A:ℝ}(hZ:1≤Z)(hδ:0≤δ)(hc:0<c)(hC:0<C)(hA:0<A)
    (data:GrowingCoreRawPhysicalInputs rho model nucleus Z ε κ δ c C A):
    GrowingCoreLocalInputs rho model nucleus Z ε κ δ (C/c) (A/c) := by
  have hzp:0<Z:=zero_lt_one.trans_le hZ
  refine ⟨?_,?_,?_⟩
  · intro m p hp
    by_cases hi:dist p (nucleus m)≤ innerRadius Z
    · have D:=data.innerCell m p hp hi
      dsimp at D
      exact actual_positive_of_scaled_center (one_div_pos.mpr hzp)
        ((show 0<c*(1+Z*dist p (nucleus m))^(-(3:ℝ)/2) by positivity).trans_le D.1)
    · have hlo:innerRadius Z≤dist p (nucleus m):=(lt_of_not_ge hi).le
      have D:=data.outerCell m p hp hlo
      have hℓ:0<dist p (nucleus m):=(Real.rpow_pos_of_pos hzp _).trans_le hlo
      have hs:0<outerScale Z (dist p (nucleus m)):=by unfold outerScale;exact Real.sqrt_pos.2 (div_pos hℓ hzp)
      exact actual_positive_of_scaled_center hs (hc.trans_le D.1)
  · intro m p hp hi
    let L:=1+Z*dist p (nucleus m)
    let d:=scaledDensity (model m) p (1/Z) 0
    let k:=L^(-(3:ℝ)/2)
    have hL:0<L:=by dsimp [L];positivity
    have hk:0<k:=Real.rpow_pos_of_pos hL _
    have D':c*k≤d ∧ NormalizedCell (innerRawDifference rho (model m) p Z) (C*k) (A*innerRawError Z L κ δ):=
      data.innerCell m p hp hi
    have H:=actual_cell_normalize hC hc hk D'.1 D'.2
    have EQ:(A*innerRawError Z L κ δ)/(c*k)=(A/c)*(innerRawError Z L κ δ*L^((3:ℝ)/2)):=by
      dsimp [k]
      rw [show -(3:ℝ)/2= -((3:ℝ)/2) by ring,Real.rpow_neg hL.le]
      field_simp [ne_of_gt hc,ne_of_gt (Real.rpow_pos_of_pos hL ((3:ℝ)/2))]
    have H':(A*innerRawError Z L κ δ)/(c*k)≤(A/c)*innerError Z L κ:=by
      rw [EQ]
      exact mul_le_mul_of_nonneg_left (actual_inner_raw_normalization hZ hL hδ) (by positivity)
    exact ⟨H.centerBound,H.holder,H.integrable,H.localError.trans H'⟩
  · intro m p hp hlo
    let ℓ:=dist p (nucleus m)
    let d:=scaledDensity (model m) p (outerScale Z ℓ) 0
    have D:=data.outerCell m p hp hlo
    have H:=actual_cell_normalize (g:=outerRawDifference rho (model m) p Z ℓ)
      (C:=C) (c:=c) (k:=1) (d:=d) (E:=A*outerError Z ℓ δ)
      hC hc zero_lt_one (by simpa using D.1) (by simpa using D.2)
    have E:(A*outerError Z ℓ δ)/(c*1)=A/c*outerError Z ℓ δ:=by ring
    exact ⟨H.centerBound,H.holder,H.integrable,E ▸ H.localError⟩

/-- Main relative pointwise growing-core conclusion directly from
the explicit unnormalized physical local statements. All normalization,
inner and outer rate simplification, radius splitting, real 3D
interpolation and model-ratio conversion are derived. -/
theorem actual_growing_core_strong_scott_relative_raw {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ c C A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hC:0<C)(hA:0<A)(data:GrowingCoreRawPhysicalInputs rho model nucleus Z ε κ δ c C A):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→
      |rho p/model m p-1|≤comparisonCoeff (C/c) (A/c)*Z^(-finalExponent ε):=
  actual_growing_core_strong_scott_relative_cells rho model nucleus hZ hε hκ hδ
    (div_pos hC hc) (div_pos hA hc) (actual_raw_cells_give_normalized rho model nucleus hZ hδ hc hC hA data)

theorem actual_growing_core_positive_relative_raw {ι:Type*}
    (rho:Space→ℝ)(model:ι→Space→ℝ)(nucleus:ι→Space)
    {Z ε κ δ c C A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hC:0<C)(hA:0<A)(data:GrowingCoreRawPhysicalInputs rho model nucleus Z ε κ δ c C A)
    (hsmall:comparisonCoeff (C/c) (A/c)*Z^(-finalExponent ε)<1):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→0<rho p:=
  actual_growing_core_density_positive rho model nucleus hZ hε hκ hδ
    (div_pos hC hc) (div_pos hA hc) (actual_raw_cells_give_normalized rho model nucleus hZ hδ hc hC hA data) hsmall

end
end ScottActual
#print axioms ScottActual.actual_inner_raw_normalization
#print axioms ScottActual.actual_cell_normalize
#print axioms ScottActual.actual_raw_cells_give_normalized
#print axioms ScottActual.actual_growing_core_strong_scott_relative_raw
#print axioms ScottActual.actual_growing_core_positive_relative_raw
