import BGKModelEnvelope

noncomputable section
namespace BGKEnergyOrbit
open Filter Set MeasureTheory
open scoped Topology SchwartzMap

abbrev Parameters := ℝ×ℝ×ℝ×ℝ
def homogeneousParameter : Parameters := (0,1,0,0)
def paramJets (g : ℝ → ℝ) (z : Parameters) (v : ℝ) :=
  modelJets g z.1 z.2.1 z.2.2.1 z.2.2.2 v

theorem model_measurable (g : 𝓢(ℝ,ℝ)) (z : Parameters) (i : Fin 6) :
    Measurable (fun v => paramJets g z v i) := by
  let y := z.1
  let b := z.2.1
  have h0 := (signed_measurable g y).comp (show Measurable (fun v : ℝ => b*v) by fun_prop)
  have h1 := (signed_derivative_measurable g y).comp (show Measurable (fun v : ℝ => b*v) by fun_prop)
  have hg₁ := (g.smooth 1).continuous_deriv_one
  have hg₂ := ((g.smooth 2).deriv').continuous_deriv_one
  let S := fun v : ℝ => if b*v<0 then (-1:ℝ) else 1
  let A := fun v : ℝ => (b*v)^2/2-y
  let R := fun v : ℝ => Real.sqrt (2*A v)
  have hS : Measurable S := Measurable.ite
    (measurableSet_lt (by fun_prop : Measurable (fun v : ℝ => b*v)) measurable_const)
    measurable_const measurable_const
  have hA : Measurable A := by dsimp [A]; fun_prop
  have hR : Measurable R := by dsimp [R]; fun_prop
  have h2 : Measurable (fun v => signedBranchDD g y (b*v)) := by
    change Measurable (fun v => if A v ≤ 0 then 0 else
      deriv (deriv g) (S v*R v) * (S v)^2/(2*A v) - deriv g (S v*R v)*S v/(R v)^3)
    exact Measurable.ite (measurableSet_le hA measurable_const) measurable_const
      ((((hg₂.measurable.comp (hS.mul hR)).mul (hS.pow_const 2)).div (measurable_const.mul hA)).sub
        (((hg₁.measurable.comp (hS.mul hR)).mul hS).div (hR.pow_const 3)))
  have hh0 : Measurable (fun v => signedBranch g y (b*v)) := h0
  have hh1 : Measurable (fun v => signedBranchD g y (b*v)) := h1
  change Measurable (fun v => modelJets g y b z.2.2.1 z.2.2.2 v i)
  fin_cases i
  · change Measurable (fun v => b*signedBranch g y (b*v)); fun_prop
  · change Measurable (fun v => -b^2*signedBranchD g y (b*v)*z.2.2.1); fun_prop
  · change Measurable (fun v => b^2*signedBranchD g y (b*v)*(b*v)); fun_prop
  · change Measurable (fun v => b^3*(signedBranchDD g y (b*v)*z.2.2.1^2-signedBranchD g y (b*v)*z.2.2.2)); fun_prop
  · change Measurable (fun v => -b^3*signedBranchDD g y (b*v)*(b*v)*z.2.2.1); fun_prop
  · change Measurable (fun v => b^3*(signedBranchDD g y (b*v)*(b*v)^2+signedBranchD g y (b*v))); fun_prop


theorem model_continuous_parameter (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (v : ℝ) (i : Fin 6) :
    ContinuousAt (fun z => paramJets g z v i) homogeneousParameter := by
  let a := fun z : Parameters => (z.1,z.2.1)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hpoint : a homogeneousParameter = (0,1) := rfl
  have h0 : ContinuousAt (fun z : ℝ×ℝ => z.2*signedBranch g z.1 (z.2*v)) (0,1) := by
    have T := scaled_signed_pointwise g v
    have H : (1:ℝ)*signedBranch g 0 (1*v)=g v := by
      simpa [signedBranch] using signed_profile_recovery g v
    change Tendsto _ _ (𝓝 (1*signedBranch g 0 (1*v)))
    rwa [H]
  obtain ⟨h1,h2⟩ := scaled_Djets_pointwise g hq hf v
  have hS₀ : ContinuousAt (fun z : Parameters => z.2.1*signedBranch g z.1 (z.2.1*v))
      homogeneousParameter := by
    rw [←hpoint] at h0
    exact h0.comp ha.continuousAt
  have hS₁ : ContinuousAt (fun z : Parameters => signedBranchD g z.1 (z.2.1*v))
      homogeneousParameter := by
    rw [←hpoint] at h1
    exact h1.comp ha.continuousAt
  have hS₂ : ContinuousAt (fun z : Parameters => signedBranchDD g z.1 (z.2.1*v))
      homogeneousParameter := by
    rw [←hpoint] at h2
    exact h2.comp ha.continuousAt
  fin_cases i
  · exact hS₀
  · change ContinuousAt (fun z : Parameters => -z.2.1^2 * signedBranchD g z.1 (z.2.1*v) * z.2.2.1) homogeneousParameter
    fun_prop
  · change ContinuousAt (fun z : Parameters => z.2.1^2 * signedBranchD g z.1 (z.2.1*v) * (z.2.1*v)) homogeneousParameter
    fun_prop
  · change ContinuousAt (fun z : Parameters => z.2.1^3*(signedBranchDD g z.1 (z.2.1*v)*z.2.2.1^2-signedBranchD g z.1 (z.2.1*v)*z.2.2.2)) homogeneousParameter
    fun_prop
  · change ContinuousAt (fun z : Parameters => -z.2.1^3*signedBranchDD g z.1 (z.2.1*v)*(z.2.1*v)*z.2.2.1) homogeneousParameter
    fun_prop
  · change ContinuousAt (fun z : Parameters => z.2.1^3*(signedBranchDD g z.1 (z.2.1*v)*(z.2.1*v)^2+signedBranchD g z.1 (z.2.1*v))) homogeneousParameter
    fun_prop

def jetLpPower (g : ℝ → ℝ) (p : ℝ) (z : Parameters) (i : Fin 6) :=
  ∫ v, |paramJets g z v i - paramJets g homogeneousParameter v i|^p

theorem jetLpPower_tendsto (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) {p : ℝ} (hp : 1<p) (i : Fin 6) :
    Tendsto (fun z => jetLpPower g p z i) (𝓝 homogeneousParameter) (𝓝 0) ∧
      ∀ᶠ z in 𝓝 homogeneousParameter, Integrable
        (fun v => |paramJets g z v i-paramJets g homogeneousParameter v i|^p) := by
  obtain ⟨C,hC,H⟩ := model_envelope g hq hf
  have Ex : ∀ᶠ z : Parameters in 𝓝 homogeneousParameter,
      |z.1|≤1 ∧ 1/2≤z.2.1 ∧ z.2.1≤2 ∧ |z.2.2.1|≤1 ∧ |z.2.2.2|≤1 := by
    have h1 : Continuous fun z : Parameters => |z.1| := by fun_prop
    have h2 : Continuous fun z : Parameters => z.2.1 := by fun_prop
    have h3 : Continuous fun z : Parameters => |z.2.2.1| := by fun_prop
    have h4 : Continuous fun z : Parameters => |z.2.2.2| := by fun_prop
    filter_upwards [
      h1.continuousAt.eventually (Iio_mem_nhds (by norm_num [homogeneousParameter] : |homogeneousParameter.1|<1)),
      h2.continuousAt.eventually (Ioo_mem_nhds (by norm_num [homogeneousParameter] : (1/2:ℝ)<homogeneousParameter.2.1)
         (by norm_num [homogeneousParameter] : homogeneousParameter.2.1<(2:ℝ))),
      h3.continuousAt.eventually (Iio_mem_nhds (by norm_num [homogeneousParameter] : |homogeneousParameter.2.2.1|<1)),
      h4.continuousAt.eventually (Iio_mem_nhds (by norm_num [homogeneousParameter] : |homogeneousParameter.2.2.2|<1))
      ] with z h1 h2 h3 h4
    exact ⟨h1.le,h2.1.le,h2.2.le,h3.le,h4.le⟩
  let V := fun (z : Parameters) (v : ℝ) =>
    |paramJets g z v i-paramJets g homogeneousParameter v i|^p
  have Hbound : ∀ᶠ z : Parameters in 𝓝 homogeneousParameter, ∀ᵐ v : ℝ,
      ‖V z v‖ ≤ (2*C)^p/(1+v^2) := by
    filter_upwards [Ex] with z hz
    refine .of_forall fun v => ?_
    have N := H z.1 z.2.1 z.2.2.1 z.2.2.2 v hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2 i
    have N0 := H 0 1 0 0 v (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
    have B : |paramJets g z v i - paramJets g homogeneousParameter v i| ≤ 2*C/(1+v^2) := by
      rw [←Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans ?_
      change ‖modelJets g z.1 z.2.1 z.2.2.1 z.2.2.2 v i‖+‖modelJets g 0 1 0 0 v i‖≤_
      rw [mul_div_assoc,two_mul]; exact add_le_add N N0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have R := Real.rpow_le_rpow (abs_nonneg _) B (by linarith : 0≤p)
    apply R.trans
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
      (by positivity) (Real.self_le_rpow_of_one_le (le_add_of_nonneg_right (sq_nonneg v)) hp.le)
  have hDom : Integrable (fun v : ℝ => (2*C)^p/(1+v^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul ((2*C)^p)
  have hLim : ∀ᵐ v : ℝ, Tendsto (fun z => V z v) (𝓝 homogeneousParameter) (𝓝 ((fun _ : ℝ=>0) v)) := by
    refine .of_forall fun v => ?_
    have hconst : ContinuousAt (fun _ : Parameters => paramJets g homogeneousParameter v i) homogeneousParameter := continuousAt_const
    have T := (model_continuous_parameter g hq hf v i).sub hconst
    have W := T.abs.rpow_const (by right; linarith : |paramJets g homogeneousParameter v i-paramJets g homogeneousParameter v i| ≠ 0 ∨ 0 ≤ p)
    simpa [V,Real.zero_rpow (by linarith : p≠0)] using
      (show Tendsto (fun z => V z v) _ (𝓝 (V homogeneousParameter v)) from W)
  have hMeas : ∀ z, Measurable (V z) := by
    intro z
    exact (continuous_abs.measurable.comp ((model_measurable g z i).sub
      (model_measurable g homogeneousParameter i))).pow_const _
  refine ⟨?_ ,?_⟩
  · simpa only [jetLpPower,integral_zero] using
      tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun z => (hMeas z).aestronglyMeasurable)
        Hbound hDom hLim
  · exact Hbound.mono (fun z hz => hDom.mono' (hMeas z).aestronglyMeasurable hz)
end BGKEnergyOrbit
