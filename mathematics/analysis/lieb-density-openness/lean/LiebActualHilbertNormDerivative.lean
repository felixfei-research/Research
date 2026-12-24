import LiebActualLocalizedDeterminantsContinuity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Sobolev conventions: the real Hilbert-space norm and its literal
regularized derivative. The norm map on weak Sobolev vectors uses these
derivative identities and strong convergence, with test-graph
realization/locality explicitly separated. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

def actualHilbertDirection {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (u : H) : H :=
  (‖u‖⁻¹:ℝ) • u

theorem actual_Hilbert_direction_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (u : H) :
    ‖actualHilbertDirection u‖≤1 := by
  by_cases hu : ‖u‖=0
  · simp [actualHilbertDirection,hu]
  · rw [actualHilbertDirection,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hu]

theorem actual_Hilbert_direction_tendsto
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : ℕ→H) (u : H) (hu : u≠0)
    (h : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n=>actualHilbertDirection (U n)) atTop (𝓝 (actualHilbertDirection u)) :=
  (h.norm.inv₀ (norm_ne_zero_iff.mpr hu)).smul h

def actualRegularizedHilbertNorm {H : Type*} [NormedAddCommGroup H] (ε : ℝ) (u : H) :=
  Real.sqrt (‖u‖^2+ε^2)-ε

def actualRegularizedHilbertDirection {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ε : ℝ) (u : H) : H := (Real.sqrt (‖u‖^2+ε^2))⁻¹ • u

theorem actual_Hilbert_norm_regularized_value
    {H : Type*} [NormedAddCommGroup H] (ε : ℝ) (hε : 0≤ε) (u : H) :
    0≤actualRegularizedHilbertNorm ε u ∧ actualRegularizedHilbertNorm ε u≤‖u‖ ∧
      ‖u‖-ε≤actualRegularizedHilbertNorm ε u := by
  have h1 : ε≤Real.sqrt (‖u‖^2+ε^2) := (Real.le_sqrt hε (by positivity)).mpr (by nlinarith [sq_nonneg (‖u‖)])
  have h2 : Real.sqrt (‖u‖^2+ε^2)≤‖u‖+ε := (Real.sqrt_le_iff).mpr
    ⟨add_nonneg (norm_nonneg _) hε,by nlinarith [mul_nonneg (norm_nonneg u) hε]⟩
  have h3 : ‖u‖≤Real.sqrt (‖u‖^2+ε^2) := (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg ε])
  unfold actualRegularizedHilbertNorm
  exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3]⟩

theorem actual_regularized_Hilbert_direction_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (ε : ℝ) (hε : 0<ε) (u : H) :
    ‖actualRegularizedHilbertDirection ε u‖≤1 := by
  have hpos : 0<Real.sqrt (‖u‖^2+ε^2) := Real.sqrt_pos.mpr (by positivity)
  have h := (Real.le_sqrt (norm_nonneg u) (by positivity : 0≤‖u‖^2+ε^2)).mpr (by nlinarith [sq_nonneg ε])
  rw [actualRegularizedHilbertDirection,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpos.le),
    ←div_eq_inv_mul]
  exact (div_le_one hpos).mpr h

theorem actual_regularized_Hilbert_norm_derivative
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ε : ℝ) (hε : 0<ε) (f : G→H) (D : G→L[ℝ]H) (x : G)
    (hf : HasFDerivAt f D x) :
    HasFDerivAt (fun x=>actualRegularizedHilbertNorm ε (f x))
      ((innerSL ℝ (actualRegularizedHilbertDirection ε (f x))).comp D) x := by
  have hpos : 0<‖f x‖^2+ε^2 := by positivity
  have hRaw := ((hf.norm_sq.add_const (ε^2)).sqrt hpos.ne').sub_const ε
  apply hRaw.congr_fderiv
  ext v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply,actualRegularizedHilbertDirection,real_inner_smul_left,smul_eq_mul]
  have hs : Real.sqrt (‖f x‖^2+ε^2)≠0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]
  norm_num [nsmul_eq_mul]

theorem actual_Hilbert_norm_derivative_nonzero
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : G→H) (D : G→L[ℝ]H) (x : G) (hx : f x≠0)
    (hf : HasFDerivAt f D x) :
    HasFDerivAt (fun x=>‖f x‖) ((innerSL ℝ (actualHilbertDirection (f x))).comp D) x := by
  have hn : 0<‖f x‖ := norm_pos_iff.mpr hx
  have hRaw := (hf.norm_sq.sqrt (sq_pos_of_pos hn).ne')
  have hF : (fun x=>Real.sqrt (‖f x‖^2))=(fun x=>‖f x‖) := by
    funext y
    rw [Real.sqrt_sq (norm_nonneg _)]
  rw [hF] at hRaw
  apply hRaw.congr_fderiv
  ext v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply,actualHilbertDirection,real_inner_smul_left,smul_eq_mul,Real.sqrt_sq (norm_nonneg _)]
  field_simp [hn.ne']
  norm_num [nsmul_eq_mul]

theorem actual_regularized_Hilbert_direction_limit
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ε : ℕ→ℝ) (hε : Tendsto ε atTop (𝓝 0)) (u : H) (hu : u≠0) :
    Tendsto (fun n=>actualRegularizedHilbertDirection (ε n) u) atTop
      (𝓝 (actualHilbertDirection u)) := by
  have h1 : Tendsto (fun n=>‖u‖^2+(ε n)^2) atTop (𝓝 (‖u‖^2)) := by
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero] using (tendsto_const_nhds (x:=‖u‖^2)).add (hε.pow 2)
  have h2 : Tendsto (fun n=>Real.sqrt (‖u‖^2+(ε n)^2)) atTop (𝓝 ‖u‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto _).comp h1
  exact (h2.inv₀ (norm_ne_zero_iff.mpr hu)).smul tendsto_const_nhds

#print axioms actual_Hilbert_direction_bound
#print axioms actual_Hilbert_direction_tendsto
#print axioms actual_Hilbert_norm_regularized_value
#print axioms actual_regularized_Hilbert_direction_bound
#print axioms actual_regularized_Hilbert_norm_derivative
#print axioms actual_Hilbert_norm_derivative_nonzero
#print axioms actual_regularized_Hilbert_direction_limit
end
end LiebFiniteSpinSewing
