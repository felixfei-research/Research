import LiebActualJointRepairAssembly

/-! Literal ε-regularization c min(r,s)/(r+ε) of Lemma 4, including
pointwise derivative formulas and bounded coefficients in the weighted
gradients. The true weak H¹ product rule follows only after a suitable
regularized Sobolev representative is realized. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

def regularizedTheta (δ ε r s : ℝ) : ℝ := slackC δ*min r s/(r+ε)

def regularizedH (δ ε r s : ℝ) : ℝ := Real.sqrt (1-(regularizedTheta δ ε r s)^2)

def regularizedRatioA (ε r : ℝ) : ℝ := r/(r+ε)
def regularizedRatioB (ε r s : ℝ) : ℝ := r*min r s/(r+ε)^2

theorem actual_regularized_ratio_bounds
    (ε r s : ℝ) (hε : 0<ε) (hr : 0≤r) (hs : 0≤s) :
    0≤regularizedRatioA ε r ∧ regularizedRatioA ε r≤1 ∧
    0≤regularizedRatioB ε r s ∧ regularizedRatioB ε r s≤1 := by
  have hD : 0<r+ε := add_pos_of_nonneg_of_pos hr hε
  have hR : r≤r+ε := le_add_of_nonneg_right hε.le
  have hM : 0≤min r s := le_min hr hs
  have hB : r*min r s≤(r+ε)^2 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left r s) hr
    have h2 := (sq_le_sq₀ hr hD.le).mpr hR
    nlinarith only [h1,h2]
  exact ⟨div_nonneg hr hD.le,(div_le_iff₀ hD).mpr (by simpa only [one_mul] using hR),
    div_nonneg (mul_nonneg hr hM) (sq_nonneg _),(div_le_iff₀ (sq_pos_of_pos hD)).mpr (by simpa only [one_mul] using hB)⟩

theorem actual_regularized_theta_bounds (δ ε r s : ℝ)
    (hδ : 0<δ) (hδ₁ : δ≤1) (hε : 0<ε) (hr : 0≤r) (hs : 0≤s) :
    0≤regularizedTheta δ ε r s ∧ regularizedTheta δ ε r s≤slackC δ ∧
      δ≤regularizedH δ ε r s := by
  have hC : 0≤slackC δ := Real.sqrt_nonneg _
  have hD : 0<r+ε := add_pos_of_nonneg_of_pos hr hε
  have hM : 0≤min r s := le_min hr hs
  have hθ : 0≤regularizedTheta δ ε r s := div_nonneg (mul_nonneg hC hM) hD.le
  have hk : regularizedTheta δ ε r s≤slackC δ := (div_le_iff₀ hD).mpr
    (mul_le_mul_of_nonneg_left ((min_le_left r s).trans (le_add_of_nonneg_right hε.le)) hC)
  have hδsq : δ^2≤1 := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  have hcSq : (slackC δ)^2=1-δ^2 := Real.sq_sqrt (sub_nonneg.mpr hδsq)
  have htSq := (sq_le_sq₀ hθ hC).mpr hk
  have hNon : 0≤1-(regularizedTheta δ ε r s)^2 := by linarith only [htSq,hcSq,sq_nonneg δ]
  refine ⟨hθ,hk,?_⟩
  unfold regularizedH
  exact (Real.le_sqrt hδ.le hNon).mpr (by linarith only [htSq,hcSq])

theorem actual_regularized_derivatives
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (r s : G→ℝ) (R M : G→L[ℝ]ℝ) (x : G) (δ ε : ℝ)
    (hδ : 0<δ) (hδ₁ : δ≤1) (hε : 0<ε) (hr : 0≤r x) (hs : 0≤s x)
    (hR : HasFDerivAt r R x) (hM : HasFDerivAt (fun x=>min (r x) (s x)) M x) :
    let θ := regularizedTheta δ ε (r x) (s x)
    let h := regularizedH δ ε (r x) (s x)
    let D := (slackC δ/(r x+ε)) • M-(slackC δ*min (r x) (s x)/(r x+ε)^2) • R
    HasFDerivAt (fun x=>regularizedTheta δ ε (r x) (s x)) D x ∧
    HasFDerivAt (fun x=>regularizedH δ ε (r x) (s x)) ((-(θ/h)) • D) x := by
  let θ := regularizedTheta δ ε (r x) (s x)
  let h := regularizedH δ ε (r x) (s x)
  let D := (slackC δ/(r x+ε)) • M-(slackC δ*min (r x) (s x)/(r x+ε)^2) • R
  have hD : 0<r x+ε := add_pos_of_nonneg_of_pos hr hε
  have hTheta : HasFDerivAt (fun x=>regularizedTheta δ ε (r x) (s x)) D x := by
    have hInv := (hasDerivAt_inv hD.ne').comp_hasFDerivAt x (hR.add_const ε)
    have hRaw := (hM.const_mul (slackC δ)).mul hInv
    have hEq : (fun x=>regularizedTheta δ ε (r x) (s x))=
        (fun y=>slackC δ*min (r y) (s y)) *
          ((fun y : ℝ=>y⁻¹) ∘ (fun y=>r y+ε)) := by
      funext y
      rfl
    rw [hEq]
    apply hRaw.congr_fderiv
    ext v
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,Function.comp_apply,smul_eq_mul]
    field_simp [hD.ne']
    ring
  have hBounds := actual_regularized_theta_bounds δ ε (r x) (s x) hδ hδ₁ hε hr hs
  have hh : 0<h := hδ.trans_le hBounds.2.2
  have hRad : (1-θ^2)≠0 := by
    intro hz
    have hz' : h=0 := by
      change Real.sqrt (1-θ^2)=0
      rw [hz,Real.sqrt_zero]
    exact hh.ne' hz'
  have hH := ((hTheta.pow 2).const_sub 1).sqrt hRad
  refine ⟨hTheta,?_⟩
  apply hH.congr_fderiv
  ext v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,Nat.reduceSub,pow_one,nsmul_eq_mul]
  change (1/(2*h))*(-(2*θ*D v))=(-(θ/h))*D v
  field_simp [hh.ne'] <;> ring

theorem actual_regularized_weighted_derivative_formula
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (δ ε r s : ℝ) (hε : 0<ε) (hr : 0≤r) (R M : G) :
    r • ((slackC δ/(r+ε)) • M-(slackC δ*min r s/(r+ε)^2) • R)=
      slackC δ • (regularizedRatioA ε r • M-regularizedRatioB ε r s • R) := by
  rw [smul_sub,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul]
  have h1 : r*(slackC δ/(r+ε))=slackC δ*regularizedRatioA ε r := by
    unfold regularizedRatioA; ring
  have h2 : r*(slackC δ*min r s/(r+ε)^2)=slackC δ*regularizedRatioB ε r s := by
    unfold regularizedRatioB; ring
  rw [h1,h2]

theorem actual_regularized_slack_positive_limits
    (δ : ℝ) (ε : ℕ→ℝ) (r s : ℝ) (hr : 0<r)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n=>regularizedTheta δ (ε n) r s) atTop (𝓝 (slackTheta δ r s)) ∧
    Tendsto (fun n=>regularizedH δ (ε n) r s) atTop (𝓝 (slackH δ r s)) ∧
    Tendsto (fun n=>regularizedRatioA (ε n) r) atTop (𝓝 1) ∧
    Tendsto (fun n=>regularizedRatioB (ε n) r s) atTop (𝓝 (slackMinRatio r s)) := by
  have hDen : Tendsto (fun n=>r+ε n) atTop (𝓝 r) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=r)).add hε
  have hθ : Tendsto (fun n=>regularizedTheta δ (ε n) r s) atTop (𝓝 (slackTheta δ r s)) := by
    simpa [regularizedTheta,slackTheta,hr] using
      (tendsto_const_nhds (x:=slackC δ*min r s)).div hDen hr.ne'
  have hh : Tendsto (fun n=>regularizedH δ (ε n) r s) atTop (𝓝 (slackH δ r s)) :=
    (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x:=(1:ℝ))).sub (hθ.pow 2))
  have hA : Tendsto (fun n=>regularizedRatioA (ε n) r) atTop (𝓝 1) := by
    simpa [regularizedRatioA,hr.ne'] using (tendsto_const_nhds (x:=r)).div hDen hr.ne'
  have hB := (tendsto_const_nhds (x:=r*min r s)).div (hDen.pow 2) (sq_pos_of_pos hr).ne'
  have he : r*min r s/r^2=slackMinRatio r s := by
    rw [slackMinRatio,if_pos hr]
    field_simp [hr.ne']
  rw [he] at hB
  exact ⟨hθ,hh,hA,hB⟩

#print axioms actual_regularized_ratio_bounds
#print axioms actual_regularized_theta_bounds
#print axioms actual_regularized_derivatives
#print axioms actual_regularized_weighted_derivative_formula
#print axioms actual_regularized_slack_positive_limits
end
end LiebFiniteSpinSewing
