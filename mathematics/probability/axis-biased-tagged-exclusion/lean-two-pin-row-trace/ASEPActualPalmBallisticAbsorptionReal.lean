import ASEPActualPalmBallisticProjectedWholeInequality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualBallisticRealAbsorption (z a k eps b:ℝ) (hz:0≤z) (ha:0≤a) (hk:0≤k) (heps:0≤eps) (hb:0≤b)
    (hsmall:4*k^2*eps≤1)
    (h:z≤a*Real.sqrt z+k*Real.sqrt ((eps*z+b)*z)):
    z≤4*(a^2+k^2*b):=by
  by_cases h0:z=0
  · rw [h0];positivity
  have hz0:0<z:=lt_of_le_of_ne hz (Ne.symm h0)
  have hs:0<Real.sqrt z:=Real.sqrt_pos.2 hz0
  have hsp:(Real.sqrt z)^2=z:=Real.sq_sqrt hz
  have hsB:0≤eps*z+b:=by positivity
  rw [Real.sqrt_mul hsB] at h
  have hh:Real.sqrt z≤a+k*Real.sqrt (eps*z+b):=by
    apply (mul_le_mul_iff_left₀ hs).mp
    calc
      Real.sqrt z*Real.sqrt z=z:=by nlinarith
      _≤a*Real.sqrt z+k*(Real.sqrt (eps*z+b)*Real.sqrt z):=h
      _=_:=by ring
  have hh2:=pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  have he:(Real.sqrt (eps*z+b))^2=eps*z+b:=Real.sq_sqrt hsB
  have hq:(a+k*Real.sqrt (eps*z+b))^2≤2*a^2+2*k^2*(eps*z+b):=by
    nlinarith [sq_nonneg (a-k*Real.sqrt (eps*z+b)),congrArg (fun x=>k^2*x) he]
  have hZ:=hh2.trans hq
  rw [hsp] at hZ
  have hsmallz:=mul_le_mul_of_nonneg_right hsmall hz
  nlinarith

theorem actualBallisticAbsorptionEps (k:ℝ) (hk:0≤k):
    let eps:=1/(4*(k+1)^2)
    0<eps∧4*k^2*eps≤1:=by
  intro eps
  have hK:0<(k+1)^2:=by positivity
  constructor
  · unfold eps;positivity
  · unfold eps
    rw [mul_one_div]
    apply (div_le_one (by positivity:0<4*(k+1)^2)).mpr
    nlinarith

theorem actualPalmProjectedDualEnergyControl (lam B:ℝ) (hlam:0<lam) (hB:0≤B)
    (f:GlobalCloudL2×GlobalCloudL2) (source:GlobalCloudL2)
    (hE:0≤actualPalmGraphEnergy f)
    (hEq:(lam:ℂ)*inner ℂ f.1 f.1-inner ℂ f.1 f.2=inner ℂ f.1 source)
    (hDual:‖inner ℂ f.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy f)):
    lam*‖f.1‖^2+actualPalmGraphEnergy f≤B^2:=by
  have h:=congrArg Complex.re hEq
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,inner_self_eq_norm_sq_to_K] at h
  norm_num [pow_two,Complex.mul_re] at h
  have he:lam*‖f.1‖^2+actualPalmGraphEnergy f≤B*Real.sqrt (actualPalmGraphEnergy f):=by
    simpa only [actualPalmGraphEnergy,sub_eq_add_neg,pow_two] using h.trans_le ((Complex.re_le_norm _).trans hDual)
  have he0:0≤lam*‖f.1‖^2:=by positivity
  have hS:=Real.sq_sqrt hE
  have hr:Real.sqrt (actualPalmGraphEnergy f)≤B:=by
    by_contra hn
    have hp:0<Real.sqrt (actualPalmGraphEnergy f):=lt_of_le_of_lt hB (lt_of_not_ge hn)
    have hh:=mul_lt_mul_of_pos_right (lt_of_not_ge hn) hp
    nlinarith
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left hr hB])

#print axioms actualBallisticRealAbsorption
#print axioms actualBallisticAbsorptionEps
#print axioms actualPalmProjectedDualEnergyControl
end
end ASEPTwoPin
