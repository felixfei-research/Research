import NativeFockR92

/-! Uniform bound and scalar squared-radius Lipschitz estimate for the
actual regular long profile, with its apparent origin singularity
removed exactly via the inner plateau. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

def regularLongScalar (s:ℝ):ℝ :=
  coulombPrefactor*((1-actualUnitCutoff s)*(max cutoffA s)⁻¹-2*deriv actualUnitCutoff s)

theorem fixed_long_regular_scalar_eq (z:PhysSpace):
    fixedRadialLong z=regularLongScalar (‖z‖^2) := by
  rw [fixed_long_literal_unit]
  unfold regularLongScalar
  by_cases h:‖z‖^2≤cutoffA
  · rw [actual_unit_cutoff_left _ h]
    simp
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h))]

theorem regular_long_scalar_bound_lipschitz :
    ∃ B L:ℝ,0≤B ∧ 0≤L ∧ (∀ s:ℝ,|regularLongScalar s|≤B) ∧
      ∀ s t:ℝ,|regularLongScalar s-regularLongScalar t|≤L*|s-t| := by
  let D:=cutoffMass⁻¹
  let A:=cutoffA⁻¹
  let c:=coulombPrefactor
  have hA:0<A:=by unfold A cutoffA;norm_num
  have hD:0≤D:=inv_nonneg.mpr cutoff_mass_pos.le
  have hc:0≤c:=by unfold c coulombPrefactor;positivity
  have hα:0<cutoffA:=by norm_num [cutoffA]
  obtain ⟨hχ,_,_,hχb,_,hdb⟩:=actual_unit_cutoff_properties
  have hU(s:ℝ):|1-actualUnitCutoff s|≤2:=(abs_sub _ _).trans (by have hh:=hχb s;rw [abs_one];linarith)
  have hV(s:ℝ):|(max cutoffA s)⁻¹|≤A:=by
    rw [abs_of_nonneg (inv_nonneg.mpr (hα.le.trans (le_max_left _ _)))]
    exact inv_anti₀ hα (le_max_left _ _)
  have hVdiff(s t:ℝ):|(max cutoffA s)⁻¹-(max cutoffA t)⁻¹|≤A^2*|s-t|:=by
    let a:=max cutoffA s
    let b:=max cutoffA t
    have ha:0<a:=hα.trans_le (le_max_left _ _)
    have hb:0<b:=hα.trans_le (le_max_left _ _)
    have hmax:|a-b|≤|s-t|:=by
      have H:=abs_max_sub_max_le_max cutoffA s cutoffA t
      simpa [a,b] using H
    have hp:cutoffA^2≤a*b:=by
      rw [pow_two]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hα.le ha.le
    change |a⁻¹-b⁻¹|≤A^2*|s-t|
    rw [show a⁻¹-b⁻¹=(b-a)/(a*b) by field_simp [ha.ne',hb.ne'],
      abs_div,abs_sub_comm b a,abs_of_nonneg (mul_nonneg ha.le hb.le)]
    calc
      _ ≤ |s-t|/(a*b):=div_le_div_of_nonneg_right hmax (by positivity)
      _ ≤ |s-t|/(cutoffA^2):=div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hp
      _ = A^2*|s-t|:=by unfold A;field_simp [hα.ne']
  refine ⟨c*(2*A+2*D),c*(D*A+2*A^2+2*D),by positivity,by positivity,?_,?_⟩
  · intro s
    unfold regularLongScalar
    rw [abs_mul,abs_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    have h1:=mul_le_mul (hU s) (hV s) (abs_nonneg _) (by positivity)
    have h2:=actual_unit_cutoff_deriv_bounded s
    change _≤2*A+2*D
    nlinarith only [h1,h2]
  · intro s t
    change |c*((1-actualUnitCutoff s)*(max cutoffA s)⁻¹-2*deriv actualUnitCutoff s)-
      c*((1-actualUnitCutoff t)*(max cutoffA t)⁻¹-2*deriv actualUnitCutoff t)|≤_
    let u:=fun s=>1-actualUnitCutoff s
    let v:=fun s=>(max cutoffA s)⁻¹
    have he:c*(u s*v s-2*deriv actualUnitCutoff s)-c*(u t*v t-2*deriv actualUnitCutoff t)=
      c*((u s-u t)*v s+u t*(v s-v t)-2*(deriv actualUnitCutoff s-deriv actualUnitCutoff t)):=by ring
    change |c*(u s*v s-2*deriv actualUnitCutoff s)-c*(u t*v t-2*deriv actualUnitCutoff t)|≤_
    rw [he,abs_mul,abs_of_nonneg hc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    have hu:|u s-u t|≤D*|s-t|:=by
      unfold u D
      rw [show 1-actualUnitCutoff s-(1-actualUnitCutoff t)=actualUnitCutoff t-actualUnitCutoff s by ring,abs_sub_comm]
      exact actual_cutoff_lipschitz _ _
    have h1:=mul_le_mul hu (hV s) (abs_nonneg _) (by positivity)
    have h2:=mul_le_mul (hU t) (hVdiff s t) (abs_nonneg _) (by positivity)
    have h3:=actual_cutoff_deriv_lipschitz s t
    have H:|(u s-u t)*v s+u t*(v s-v t)-2*(deriv actualUnitCutoff s-deriv actualUnitCutoff t)|≤
        |(u s-u t)*v s|+|u t*(v s-v t)|+|2*(deriv actualUnitCutoff s-deriv actualUnitCutoff t)| :=
      (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] at H
    change |(u s-u t)*v s+u t*(v s-v t)-2*(deriv actualUnitCutoff s-deriv actualUnitCutoff t)|≤_
    change |deriv actualUnitCutoff s-deriv actualUnitCutoff t|≤D*|s-t| at h3
    nlinarith only [H,h1,h2,h3]

end NeutralFrohlichFock
