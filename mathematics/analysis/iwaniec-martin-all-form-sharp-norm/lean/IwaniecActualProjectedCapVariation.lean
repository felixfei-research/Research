import IwaniecActualClosedPhysicalConstraint

/-! Both signed perturbations remain in the actual weak, pointwise
constrained set, not an abstract admissibility premise. Formula (2.5)
can be applied to the original mollified potential whenever the
smoothed derivative and actual cutoff jets are realized in L². -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
set_option synthInstance.maxHeartbeats 100000
variable {Q U E T : Type*} [MeasurableSpace Q]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (μ : Measure Q)

theorem literal_weak_gauge_pairing_preserved (W : T→H2 μ U) (v : H2 μ U) (φ : T) :
    ⟪W φ,weakGaugePi μ W v⟫=⟪W φ,v⟫ := congrFun (literal_dPi_equals_d μ W v) φ

theorem actual_two_sign_pointRadius (R ε : ℝ) (z w : H2 μ E)
    (hz : z∈pointRadius μ R)
    (hw : ∀ᵐ q ∂μ,‖w q‖≤ε)
    (hslack : ∀ᵐ q ∂μ,w q≠0→‖z q‖≤R-ε) :
    z+w∈pointRadius μ R ∧ z-w∈pointRadius μ R := by
  constructor
  · change ∀ᵐ q ∂μ,‖(z+w) q‖≤R
    filter_upwards [hz,hw,hslack,Lp.coeFn_add z w] with x hzx hwx hsl he
    change (z+w) x=z x+w x at he
    rw [he]
    by_cases h0 : w x=0
    · simpa [h0] using hzx
    · exact (norm_add_le _ _).trans (by linarith only [hwx,hsl h0])
  · change ∀ᵐ q ∂μ,‖(z-w) q‖≤R
    filter_upwards [hz,hw,hslack,Lp.coeFn_sub z w] with x hzx hwx hsl he
    change (z-w) x=z x-w x at he
    rw [he]
    by_cases h0 : w x=0
    · simpa [h0] using hzx
    · exact (norm_sub_le _ _).trans (by linarith only [hwx,hsl h0])

theorem literal_projected_two_sign_admissibility (W : T→H2 μ U) (V : T→H2 μ E)
    (a : H2 μ E) (R ε : ℝ) (ζ ψ : H2 μ U) (z w : H2 μ E)
    (hFix : weakGaugePi μ W ζ=ζ)
    (hz : z∈pointRadius μ R)
    (hZ : ∀ φ,⟪V φ,z⟫=⟪V φ,a⟫+⟪W φ,ζ⟫)
    (hW : ∀ φ,⟪V φ,w⟫=⟪W φ,ψ⟫)
    (hw : ∀ᵐ q ∂μ,‖w q‖≤ε)
    (hslack : ∀ᵐ q ∂μ,w q≠0→‖z q‖≤R-ε) :
    ζ+weakGaugePi μ W ψ∈weakRadiusConstraint μ W V a R ∧
      ζ-weakGaugePi μ W ψ∈weakRadiusConstraint μ W V a R := by
  obtain ⟨hp,hm⟩ := actual_two_sign_pointRadius μ R ε z w hz hw hslack
  constructor
  · refine ⟨by rw [map_add,hFix,weakGaugePi_idem],z+w,hp,?_⟩
    intro φ
    rw [inner_add_right,hZ,hW,inner_add_right,literal_weak_gauge_pairing_preserved]
    ring
  · refine ⟨by rw [map_sub,hFix,weakGaugePi_idem],z-w,hm,?_⟩
    intro φ
    rw [inner_sub_right,hZ,hW,inner_sub_right,literal_weak_gauge_pairing_preserved]
    ring

theorem literal_minimizers_contractive (W : T→H2 μ U) (V : T→H2 μ E) (a : H2 μ E) (R : ℝ)
    (x y p q : H2 μ U) (hp : p∈weakRadiusConstraint μ W V a R) (hq : q∈weakRadiusConstraint μ W V a R)
    (hmp : ‖x-p‖=⨅ v : weakRadiusConstraint μ W V a R,‖x-(v:H2 μ U)‖)
    (hmq : ‖y-q‖=⨅ v : weakRadiusConstraint μ W V a R,‖y-(v:H2 μ U)‖) :
    ‖p-q‖≤‖x-y‖ := by
  have hC := literal_convex_weak_constraint μ W V a R
  have hx := (norm_eq_iInf_iff_real_inner_le_zero hC hp).1 hmp q hq
  have hy := (norm_eq_iInf_iff_real_inner_le_zero hC hq).1 hmq p hp
  let r := p-q
  have hxr : 0≤⟪x-p,r⟫ := by
    change 0≤⟪x-p,p-q⟫
    rw [show q-p = -(p-q) by abel,inner_neg_right] at hx
    linarith
  have hyr : ⟪y-q,r⟫≤0 := hy
  have he : x-y=(x-p)-(y-q)+r := by dsimp [r]; abel
  have hI : ‖r‖*‖r‖≤‖x-y‖*‖r‖ := calc
    _=⟪r,r⟫ := by rw [real_inner_self_eq_norm_sq,pow_two]
    _≤⟪x-y,r⟫ := by
      have hInner : ⟪x-y,r⟫=⟪x-p,r⟫-⟪y-q,r⟫+⟪r,r⟫ := by
        calc ⟪x-y,r⟫=⟪(x-p)-(y-q)+r,r⟫ := congrArg (fun z=>⟪z,r⟫) he
             _=_ := by rw [inner_add_left,inner_sub_left]
      rw [hInner]
      linarith only [hxr,hyr]
    _≤_ := real_inner_le_norm _ _
  change ‖r‖≤‖x-y‖
  by_cases h0 : r=0
  · simpa [h0] using norm_nonneg (x-y)
  · exact le_of_mul_le_mul_right hI (norm_pos_iff.mpr h0)

#print axioms IwaniecMartin.literal_weak_gauge_pairing_preserved
#print axioms IwaniecMartin.actual_two_sign_pointRadius
#print axioms IwaniecMartin.literal_projected_two_sign_admissibility
#print axioms IwaniecMartin.literal_minimizers_contractive
end IwaniecMartin
