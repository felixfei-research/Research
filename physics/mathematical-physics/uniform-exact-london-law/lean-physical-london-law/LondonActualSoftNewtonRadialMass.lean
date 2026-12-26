import LondonActualSoftNewtonWeakDivergence
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonRadialSoft (r:ℝ):ℝ:=(Real.sqrt (1+r^2))⁻¹
def londonRadialPrimitive (r:ℝ):ℝ:=r^3*(londonRadialSoft r)^3

theorem actual_london_radial_soft_derivative (r:ℝ):
    HasDerivAt londonRadialSoft (-r*(londonRadialSoft r)^3) r:=by
  have hp:0<1+r^2:=by positivity
  have hs:=Real.sqrt_pos.2 hp
  have H:=((hasDerivAt_id r).pow 2).const_add 1
  have H1:=H.sqrt hp.ne'
  have H2:=(hasDerivAt_inv hs.ne').comp r H1
  convert H2 using 1
  unfold londonRadialSoft
  simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat]
  field_simp [hs.ne']
  <;> ring

theorem actual_london_radial_primitive_derivative (r:ℝ):
    HasDerivAt londonRadialPrimitive (r^2*(3*(londonRadialSoft r)^5)) r:=by
  have H:=((hasDerivAt_id r).pow 3).mul ((actual_london_radial_soft_derivative r).pow 3)
  convert H using 1
  unfold londonRadialSoft
  norm_num [id_eq,Pi.pow_apply]
  have hp:0<1+r^2:=by positivity
  have hs:=Real.sqrt_pos.2 hp
  have hs2:=Real.sq_sqrt hp.le
  field_simp [hs.ne']
  have HH:r^2*(Real.sqrt (1+r^2))^2=r^2*(1+r^2):=by rw [hs2]
  nlinarith only [HH]

theorem actual_london_radial_primitive_limit:
    Tendsto londonRadialPrimitive atTop (𝓝 1):=by
  have hI:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have H:Tendsto (fun r:ℝ=>1+(r⁻¹)^2) atTop (𝓝 1):=by
    simpa using tendsto_const_nhds.add (hI.pow 2)
  have H1:Tendsto (fun r:ℝ=>Real.sqrt (1+(r⁻¹)^2)) atTop (𝓝 1):=by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.comp H
  have H2:Tendsto (fun r:ℝ=>(Real.sqrt (1+(r⁻¹)^2))⁻¹^3) atTop (𝓝 1):=by
    simpa using (H1.inv₀ (by norm_num: (1:ℝ)≠0)).pow 3
  apply H2.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have hrp:0<r:=zero_lt_one.trans_le hr
  have H3:Real.sqrt (1+r^2)=r*Real.sqrt (1+(r⁻¹)^2):=by
    have he:1+r^2=r^2*(1+(r⁻¹)^2):=by field_simp [hrp.ne'];ring
    rw [he,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hrp.le]
  unfold londonRadialPrimitive londonRadialSoft
  rw [H3,mul_inv]
  field_simp [hrp.ne',(Real.sqrt_pos.2 (by positivity:0<1+(r⁻¹)^2)).ne']

theorem actual_london_soft_radial_integral:
    IntegrableOn (fun r:ℝ=>r^2*(3*(londonRadialSoft r)^5)) (Ioi 0) ∧
      (∫r in Ioi (0:ℝ),r^2*(3*(londonRadialSoft r)^5))=1:=by
  have hD:∀x∈Ici (0:ℝ),HasDerivAt londonRadialPrimitive (x^2*(3*(londonRadialSoft x)^5)) x:=
    fun x _=>actual_london_radial_primitive_derivative x
  have hN:∀x∈Ioi (0:ℝ),0≤x^2*(3*(londonRadialSoft x)^5):=by
    intro x _
    unfold londonRadialSoft
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hD hN actual_london_radial_primitive_limit,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD hN actual_london_radial_primitive_limit]
  norm_num [londonRadialPrimitive]

/-- Exact 3D soft point charge mass, from stock actual Haar polar
change of variables and explicit one-dimensional FTC. Physical
normalization μ(ball unit)=4π/3 gives mass 4π. -/
theorem actual_london_soft_unit_charge_mass
    (hDim:Module.finrank ℝ E=3):
    Integrable (londonSoftNewtonDensity 1 (0:E)) μ ∧
      (∫x,londonSoftNewtonDensity 1 (0:E) x ∂μ)=3*μ.real (ball (0:E) 1):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let f:=fun r:ℝ=>3*(londonRadialSoft r)^5
  have hEq:londonSoftNewtonDensity 1 (0:E)=fun x=>f ‖x‖:=by
    funext x
    unfold londonSoftNewtonDensity londonSoftCoulomb f londonRadialSoft
    rw [show (0:E)-x=-x by abel,norm_neg]
    norm_num
  rw [hEq]
  constructor
  · rw [integrable_fun_norm_addHaar μ (f:=f),hDim]
    simpa [f,smul_eq_mul] using actual_london_soft_radial_integral.1
  · rw [integral_fun_norm_addHaar μ f,hDim]
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
    change 3*(μ.real (ball (0:E) 1)*(∫ r in Ioi (0:ℝ),r^2*(3*(londonRadialSoft r)^5)))=_
    rw [actual_london_soft_radial_integral.2,mul_one]

#print axioms actual_london_radial_soft_derivative
#print axioms actual_london_radial_primitive_derivative
#print axioms actual_london_radial_primitive_limit
#print axioms actual_london_soft_radial_integral
#print axioms actual_london_soft_unit_charge_mass
end
end LondonLower
