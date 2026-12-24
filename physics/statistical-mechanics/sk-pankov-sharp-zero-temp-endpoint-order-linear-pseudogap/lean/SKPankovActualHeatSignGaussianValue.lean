import SKPankovActualThirdDerivativeGaussianTail
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The exact normalized Gaussian heat evolution of the sign datum,
expressed by its error-function integral. This proves the Gaussian
value-tail bound consumed by the derivative proof rather than taking
the final heat decay estimate as an input. -/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace SKPankov
noncomputable section

def actualHeatSignErf (x : ℝ) : ℝ :=
  (2/Real.sqrt Real.pi)*(∫ r in 0..x,Real.exp (-r^2))

theorem actualHeatSignErf_pos_at_unit_scale :
    0<actualHeatSignErf (1/Real.sqrt 2) := by
  have hx : 0<1/Real.sqrt (2:ℝ) := by positivity
  have hI : 0<(∫ r in (0:ℝ)..1/Real.sqrt 2,Real.exp (-r^2)) :=
    intervalIntegral.integral_pos hx (by fun_prop)
      (fun _ _=>(Real.exp_pos _).le) ⟨0,⟨le_rfl,hx.le⟩,Real.exp_pos _⟩
  unfold actualHeatSignErf
  positivity

theorem actual_gaussian_tail_shift (z : ℝ) (hz : 0≤z) :
    (∫ r in Ioi z,Real.exp (-r^2))≤Real.exp (-z^2)*(Real.sqrt Real.pi/2) := by
  let g (r : ℝ) := Real.exp (-r^2)
  have hg : Integrable g := by
    simpa only [g,one_mul,neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  let f : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight z
  have hf : MeasurePreserving f volume volume := measurePreserving_add_right volume z
  have he : f ⁻¹' Ioi z=Ioi 0 := by
    ext r
    change z<r+z ↔ 0<r
    constructor <;> intro h <;> linarith only [h]
  have hI : IntegrableOn (fun r=>g (r+z)) (Ioi 0) := by
    have h := (hf.integrableOn_comp_preimage f.measurableEmbedding (s:=Ioi z) (f:=g)).mpr hg.integrableOn
    rw [he] at h
    exact h
  have hChange : (∫ r in Ioi 0,g (r+z))=∫ r in Ioi z,g r := by
    have h := hf.setIntegral_preimage_emb f.measurableEmbedding g (Ioi z)
    rw [he] at h
    exact h
  have hPt (r : ℝ) (hr : r∈Ioi 0) : g (r+z)≤Real.exp (-z^2)*g r := by
    dsimp [g]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (hr.le : 0≤r) hz]
  have h := setIntegral_mono_on hI (hg.const_mul (Real.exp (-z^2))).integrableOn measurableSet_Ioi hPt
  rw [hChange,integral_const_mul] at h
  have hGauss : (∫ r in Ioi 0,g r)=Real.sqrt Real.pi/2 := by
    simpa only [g,one_mul,neg_mul,div_one] using integral_gaussian_Ioi 1
  rw [hGauss] at h
  exact h

theorem actual_heat_sign_erf_tail (z : ℝ) (hz : 0≤z) :
    1-actualHeatSignErf z≤Real.exp (-z^2) := by
  let g (r : ℝ) := Real.exp (-r^2)
  have hg : Integrable g := by
    simpa only [g,one_mul,neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have hunion : Ioc 0 z∪Ioi z=Ioi 0 := by
    ext r
    change ((0<r∧r≤z)∨z<r)↔0<r
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hz.trans_lt h
    · intro hr
      exact (le_or_gt r z).elim (fun h=>Or.inl ⟨hr,h⟩) (fun h=>Or.inr h)
  have hGauss : (∫ r in Ioi 0,g r)=Real.sqrt Real.pi/2 := by
    simpa only [g,one_mul,neg_mul,div_one] using integral_gaussian_Ioi 1
  have hSplit := setIntegral_union (f:=g) (Ioc_disjoint_Ioi (a:=(0:ℝ)) (le_rfl (a:=z))) measurableSet_Ioi
    hg.integrableOn hg.integrableOn
  rw [hunion,hGauss,← intervalIntegral.integral_of_le hz] at hSplit
  have hTail := actual_gaussian_tail_shift z hz
  change (∫ r in Ioi z,g r)≤Real.exp (-z^2)*(Real.sqrt Real.pi/2) at hTail
  have hπ : 0<Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hA : Real.sqrt Real.pi/2-(∫ r in (0:ℝ)..z,g r)≤Real.exp (-z^2)*(Real.sqrt Real.pi/2) := by
    linarith only [hSplit,hTail]
  have hMul := mul_le_mul_of_nonneg_left hA (by positivity : 0≤2/Real.sqrt Real.pi)
  unfold actualHeatSignErf
  dsimp [g] at hMul
  have hLHS : 2/Real.sqrt Real.pi*(Real.sqrt Real.pi/2-(∫ r in (0:ℝ)..z,Real.exp (-r^2))) =
      1-(2/Real.sqrt Real.pi)*(∫ r in (0:ℝ)..z,Real.exp (-r^2)) := by field_simp [hπ.ne']
  have hRHS : 2/Real.sqrt Real.pi*(Real.exp (-z^2)*(Real.sqrt Real.pi/2))=Real.exp (-z^2) := by
    field_simp [hπ.ne']
  rwa [hLHS,hRHS] at hMul

theorem actual_heat_barrier_supplies_gaussian_value
    (m : ℝ→ℝ) (s : ℝ) (hs : 0<s) (hOdd : ∀ x,m (-x)= -m x)
    (hBound : ∀ x,|m x|≤1) (hPos : ∀ x,0≤x→0≤m x)
    (hHeat : ∀ x,0≤x→actualHeatSignErf (x/(Real.sqrt 2*s))≤m x) :
    actualHeatSignErf (1/Real.sqrt 2)≤m s ∧
      ∀ x,1-(m x)^2≤2*Real.exp (-(1/2:ℝ)*(x/s)^2) := by
  have hRootTwo : 0<Real.sqrt (2:ℝ) := by positivity
  have hVal := hHeat s hs.le
  rw [show s/(Real.sqrt 2*s)=1/Real.sqrt 2 by field_simp] at hVal
  refine ⟨hVal,?_⟩
  have hPosTail (x : ℝ) (hx : 0≤x) : 1-(m x)^2≤2*Real.exp (-(1/2:ℝ)*(x/s)^2) := by
    have hz : 0≤x/(Real.sqrt 2*s) := by positivity
    have hu : m x≤1 := (le_abs_self _).trans (hBound x)
    have hm := hPos x hx
    have h := actual_heat_sign_erf_tail (x/(Real.sqrt 2*s)) hz
    have he : (x/(Real.sqrt 2*s))^2=(1/2:ℝ)*(x/s)^2 := by
      calc
        _ = x^2/((Real.sqrt 2)^2*s^2) := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; ring
    rw [he,show -((1/2:ℝ)*(x/s)^2)= -(1/2:ℝ)*(x/s)^2 by ring] at h
    have h' : 1-m x≤Real.exp (-(1/2:ℝ)*(x/s)^2) := by
      linarith only [h,hHeat x hx]
    nlinarith only [h',sq_nonneg (1-m x)]
  intro x
  rcases le_or_gt 0 x with hx|hx
  · exact hPosTail x hx
  · have h := hPosTail (-x) (neg_nonneg.mpr hx.le)
    rw [hOdd,neg_sq,neg_div,neg_sq] at h
    exact h

#print axioms actualHeatSignErf_pos_at_unit_scale
#print axioms actual_gaussian_tail_shift
#print axioms actual_heat_sign_erf_tail
#print axioms actual_heat_barrier_supplies_gaussian_value

end
end SKPankov
