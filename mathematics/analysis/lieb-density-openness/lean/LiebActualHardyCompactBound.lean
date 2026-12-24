import LiebActualHardyCompactIntegration

/-! Exact relative Hardy estimate for actual compact C¹ wave
graphs, using the centered regularized vector-field divergence and
a genuine sum of Hilbert squares. This gives the original sharp
constant 4/(D-2)^2, without an assumed Hardy theorem. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualHardyLambda (N d:ℕ):ℝ := (((N*(d+1):ℕ):ℝ)-2)/2

theorem actual_hardy_lambda_pos (hD:2<N*(d+1)) : 0<actualHardyLambda N d := by
  unfold actualHardyLambda
  exact div_pos (sub_pos.mpr (by exact_mod_cast hD)) (by norm_num)

theorem actual_hardy_completed_square_pointwise (hD:2<N*(d+1)) (ε:ℝ) (hε:0<ε) (v:H) (w:I→H) (x:X) :
    (actualHardyLambda N d)^2*(‖v‖^2/(actualPhysicalRadiusSq x+ε))≤
      (∑ i:I,‖w i‖^2)+actualHardyLambda N d*
        (∑ i:I,(actualHardyFieldJet ε i x*‖v‖^2+2*actualHardyField ε i x*inner ℝ v (w i))) := by
  let a:=actualHardyLambda N d
  have ha:0<a:=actual_hardy_lambda_pos hD
  have hs : (0:ℝ)≤∑ i:I,‖(a*actualHardyField ε i x) • v+w i‖^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hex (i:I) : ‖(a*actualHardyField ε i x) • v+w i‖^2 =
      ‖w i‖^2+a^2*(actualHardyField ε i x)^2*‖v‖^2+
        a*(2*actualHardyField ε i x*inner ℝ v (w i)) := by
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left]
    ring
  simp_rw [hex] at hs
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum] at hs
  have hS := actual_hardy_field_square_sum ε hε x
  have hJ := actual_hardy_divergence_lower ε hε x
  have hK : (a^2*(∑ i:I,(actualHardyField ε i x)^2))*‖v‖^2≤
      a^2*(actualPhysicalRadiusSq x+ε)⁻¹*‖v‖^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (sq_nonneg _)) (sq_nonneg _)
  have haD : ((N*(d+1):ℕ):ℝ)-2=2*a := by unfold a actualHardyLambda; ring
  rw [haD,div_eq_mul_inv] at hJ
  have hV := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (sq_nonneg ‖v‖)) ha.le
  change a^2*(‖v‖^2/(actualPhysicalRadiusSq x+ε))≤_
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,div_eq_mul_inv]
  change a^2*(‖v‖^2*(actualPhysicalRadiusSq x+ε)⁻¹)≤
    (∑ i:I,‖w i‖^2)+a*((∑ i:I,actualHardyFieldJet ε i x)*‖v‖^2+(∑ i:I,(2*actualHardyField ε i x*inner ℝ v (w i))))
  linarith only [hs,hK,hV]

theorem actual_hardy_compact_regularized_squared
    (hD:2<N*(d+1)) (ε:ℝ) (hε:0<ε) (v:X→H) (w:I→X→H)
    (hv:Continuous v) (hw:∀ i,Continuous (w i)) (hV:HasCompactSupport v) (hW:∀ i,HasCompactSupport (w i))
    (hDer:∀ i Y z t,HasDerivAt (fun s=>v (i.1.insertNth (i.2.insertNth s z) Y))
      (w i (i.1.insertNth (i.2.insertNth t z) Y)) t) :
    (actualHardyLambda N d)^2*(∫ x,‖v x‖^2/(actualPhysicalRadiusSq x+ε))≤∑ i:I,∫ x,‖w i x‖^2 := by
  let a:=actualHardyLambda N d
  let D (i:I) (x:X):ℝ:=actualHardyFieldJet ε i x*‖v x‖^2+2*actualHardyField ε i x*inner ℝ (v x) (w i x)
  let energy (x:X):ℝ:=∑ i:I,‖w i x‖^2
  let P (x:X):ℝ:=‖v x‖^2/(actualPhysicalRadiusSq x+ε)
  have hD0 i : (∫ x,D i x)=0 := actual_hardy_compact_field_product_integral_zero ε hε i v w hv hw hV hW hDer
  have hWI i : Integrable (fun x=>‖w i x‖^2) := (hw i).norm.pow 2 |>.integrable_of_hasCompactSupport
    ((hW i).norm.comp_left (g:=fun t:ℝ=>t^2) (by simp))
  have hE:Integrable energy := integrable_finset_sum _ (fun i _=>hWI i)
  have hDI i : Integrable (D i) := by
    have hInner:HasCompactSupport (fun x=>inner ℝ (v x) (w i x)) := by
      apply HasCompactSupport.intro hV.isCompact
      intro x hx
      have h0:v x=0 := by by_contra h; exact hx (subset_closure h)
      rw [h0,inner_zero_left]
    exact (((actual_hardy_field_jet_continuous ε hε i).mul (hv.norm.pow 2)).integrable_of_hasCompactSupport
      ((hV.norm.comp_left (g:=fun t:ℝ=>t^2) (by simp)).mul_left)).add
      (((continuous_const.mul (actual_hardy_field_smooth ε hε i).continuous).mul (hv.inner (hw i))).integrable_of_hasCompactSupport hInner.mul_left)
  have hSum : Integrable (fun x=>∑ i:I,D i x) := integrable_finset_sum _ (fun i _=>hDI i)
  have hP:Integrable P := by
    have hC:Continuous P := (hv.norm.pow 2).div (actual_physical_radius_sq_smooth.continuous.add continuous_const)
      (fun x=>ne_of_gt (actual_hardy_denominator_pos ε hε x))
    have hK:HasCompactSupport P := by
      apply HasCompactSupport.intro hV.isCompact
      intro x hx
      have he:v x=0 := by by_contra h; exact hx (subset_closure h)
      simp [P,he]
    exact hC.integrable_of_hasCompactSupport hK
  have hI:=integral_mono (hP.const_mul (a^2)) (hE.add (hSum.const_mul a))
    (fun x=>actual_hardy_completed_square_pointwise hD ε hε (v x) (fun i=>w i x) x)
  change (∫ x,a^2*P x)≤∫ x,energy x+a*(∑ i:I,D i x) at hI
  rw [integral_const_mul,integral_add hE (hSum.const_mul a),integral_const_mul,integral_finset_sum _ (fun i _=>hDI i)] at hI
  simp only [hD0,Finset.sum_const_zero,mul_zero,add_zero] at hI
  rw [show (∫ x,energy x)=∑ i:I,∫ x,‖w i x‖^2 from integral_finset_sum _ (fun i _=>hWI i)] at hI
  exact hI

#print axioms actual_hardy_lambda_pos
#print axioms actual_hardy_completed_square_pointwise
#print axioms actual_hardy_compact_regularized_squared
end LiebFiniteSpinSewing
