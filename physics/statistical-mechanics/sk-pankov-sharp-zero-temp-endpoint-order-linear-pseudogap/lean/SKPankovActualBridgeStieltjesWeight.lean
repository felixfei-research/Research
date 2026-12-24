import SKPankovActualMainEndpointManuscript

/-! The exact Brownian bridge density comparison. First establish the
pathwise Stieltjes tilt comparison for the literal shifted bridge
U(r)+(r/t)x with the true positive Stieltjes measure. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

theorem actual_bridge_stieltjes_weight_lower
    (ν : Measure ℝ) [IsFiniteMeasure ν] (t G x : ℝ) (ht : 0<t) (hG : 0≤G)
    (hMass : ν.real univ≤G) (hSupport : ∀ᵐ r ∂ν,r∈Ioc 0 t)
    (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (hLip : ∀ r y z,|u r y-u r z|≤|y-z|)
    (hI₀ : Integrable (fun r=>u r (U r)) ν)
    (hIx : Integrable (fun r=>u r (U r+(r/t)*x)) ν) :
    Real.exp (-(G*|x|))*Real.exp (-(∫ r,u r (U r) ∂ν)) ≤
      Real.exp (-(∫ r,u r (U r+(r/t)*x) ∂ν)) := by
  have hPt : ∀ᵐ r ∂ν,u r (U r+(r/t)*x)≤u r (U r)+|x| := by
    filter_upwards [hSupport] with r hr
    have h := hLip r (U r+(r/t)*x) (U r)
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (div_nonneg hr.1.le ht.le)] at h
    have hh : r/t≤1 := (div_le_one ht).mpr hr.2
    have hab : (r/t)*|x|≤|x| := mul_le_of_le_one_left (abs_nonneg _) hh
    have hlin := le_abs_self (u r (U r+(r/t)*x)-u r (U r))
    linarith only [h,hab,hlin]
  have h := integral_mono_ae hIx (hI₀.add (integrable_const |x|)) hPt
  change (∫ r,u r (U r+(r/t)*x) ∂ν)≤∫ r,u r (U r)+|x| ∂ν at h
  rw [integral_add hI₀ (integrable_const |x|),integral_const,smul_eq_mul] at h
  have hMass' := mul_le_mul_of_nonneg_right hMass (abs_nonneg x)
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [h,hMass'])

theorem actual_expect_bridge_stieltjes_weight_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (t G x : ℝ) (ht : 0<t) (hG : 0≤G)
    (hMass : ν.real univ≤G) (hSupport : ∀ᵐ r ∂ν,r∈Ioc 0 t)
    (u : ℝ → ℝ → ℝ) (U : Ω → ℝ → ℝ)
    (hLip : ∀ r y z,|u r y-u r z|≤|y-z|)
    (hPaths : ∀ᵐ ω ∂P,Integrable (fun r=>u r (U ω r)) ν ∧
      Integrable (fun r=>u r (U ω r+(r/t)*x)) ν)
    (hI₀ : Integrable (fun ω=>Real.exp (-(∫ r,u r (U ω r) ∂ν))) P)
    (hIx : Integrable (fun ω=>Real.exp (-(∫ r,u r (U ω r+(r/t)*x) ∂ν))) P) :
    Real.exp (-(G*|x|))*(∫ ω,Real.exp (-(∫ r,u r (U ω r) ∂ν)) ∂P) ≤
      ∫ ω,Real.exp (-(∫ r,u r (U ω r+(r/t)*x) ∂ν)) ∂P := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hI₀.const_mul _) hIx
  filter_upwards [hPaths] with ω h
  exact actual_bridge_stieltjes_weight_lower ν t G x ht hG hMass hSupport u (U ω) hLip h.1 h.2

#print axioms actual_bridge_stieltjes_weight_lower
#print axioms actual_expect_bridge_stieltjes_weight_lower

end
end SKPankov
