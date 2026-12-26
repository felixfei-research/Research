import IntegratedFBMActualTailInteger
import Mathlib.Algebra.Order.Floor.Semiring

namespace IntegratedFBM
noncomputable section
open Set Filter
open scoped Topology BigOperators

/-- The required two-sided tail for the literal spectral product, at
every real shift κ>0. Convex interpolation uses the neighbouring integer
upper bounds and next integer secant for the lower bound. -/
theorem actual_stirling_tails_of_euler_product : ActualStirlingTails := by
  intro H κ hH hH' hκ
  let n:ℕ:=⌊κ⌋₊
  let δ:ℝ:=κ-(n:ℝ)
  have hnle:(n:ℝ)≤κ:=Nat.floor_le hκ.le
  have hkn:κ<(n:ℝ)+1:=Nat.lt_floor_add_one κ
  have hδ:0≤δ:=sub_nonneg.mpr hnle
  have hδ1:δ≤1:=by dsimp [δ];linarith
  obtain ⟨l₀,b₀,hl₀,hb₀,h₀⟩:=actual_normalized_lamperti_nat_tail hH hH' n
  obtain ⟨l₁,b₁,hl₁,hb₁,h₁⟩:=actual_normalized_lamperti_nat_tail hH hH' (n+1)
  obtain ⟨l₂,b₂,hl₂,hb₂,h₂⟩:=actual_normalized_lamperti_nat_tail hH hH' (n+2)
  let L:ℝ:=(2-δ)*Real.log l₁-(1-δ)*Real.log b₂
  let U:ℝ:=(1-δ)*Real.log b₀+δ*Real.log b₁
  refine ⟨lampertiTailThreshold,Real.exp L,Real.exp U,
    zero_lt_one.trans_le actual_tail_threshold_ge_one,Real.exp_pos _,Real.exp_pos _,?_⟩
  intro x hx
  let y:=|x|
  have hyp:0<y:=zero_lt_one.trans_le (actual_tail_threshold_ge_one.trans hx)
  have hY:normalizedLampertiProduct H κ x=normalizedLampertiProduct H κ y:=by
    by_cases hn:0≤x
    · rw [show y=x by dsimp [y];rw [abs_of_nonneg hn]]
    · rw [show y= -x by dsimp [y];rw [abs_of_neg (lt_of_not_ge hn)],actual_normalized_product_even]
  have hPos:∀ t:ℝ,0≤t→0<normalizedLampertiProduct H t y:=
    fun t ht=>actual_normalized_product_positive hH hH' ht
  have logBounds(k:ℕ)(l b:ℝ)(hl:0<l)(hb:0<b)
      (h:l*y^(-(1+2*(k:ℝ)))≤normalizedLampertiProduct H k y∧
        normalizedLampertiProduct H k y≤b*y^(-(1+2*(k:ℝ)))) :
      Real.log l-(1+2*(k:ℝ))*Real.log y≤Real.log (normalizedLampertiProduct H k y)∧
      Real.log (normalizedLampertiProduct H k y)≤Real.log b-(1+2*(k:ℝ))*Real.log y := by
    have lo:=Real.log_le_log (by positivity :0<l*y^(-(1+2*(k:ℝ)))) h.1
    have hi:=Real.log_le_log (hPos k (by positivity)) h.2
    rw [Real.log_mul (ne_of_gt hl) (ne_of_gt (Real.rpow_pos_of_pos hyp _)),Real.log_rpow hyp] at lo
    rw [Real.log_mul (ne_of_gt hb) (ne_of_gt (Real.rpow_pos_of_pos hyp _)),Real.log_rpow hyp] at hi
    constructor <;> linarith
  have A:=logBounds n l₀ b₀ hl₀ hb₀ (h₀ y hx)
  have B:=logBounds (n+1) l₁ b₁ hl₁ hb₁ (h₁ y hx)
  have C:=logBounds (n+2) l₂ b₂ hl₂ hb₂ (h₂ y hx)
  push_cast at B C
  have cv:=actual_lamperti_product_log_convex hH hH' y
  have hn₀:(n:ℝ)∈Ici (0:ℝ):=by change 0≤(n:ℝ);positivity
  have hn₁:(n:ℝ)+1∈Ici (0:ℝ):=by change 0≤(n:ℝ)+1;positivity
  have hn₂:(n:ℝ)+2∈Ici (0:ℝ):=by change 0≤(n:ℝ)+2;positivity
  have hk:κ∈Ici (0:ℝ):=hκ.le
  have comb:(1-δ)*(n:ℝ)+δ*((n:ℝ)+1)=κ:=by
    dsimp [δ];ring
  have upper:Real.log (normalizedLampertiProduct H κ y)≤
      (1-δ)*Real.log (normalizedLampertiProduct H n y)+δ*Real.log (normalizedLampertiProduct H ((n:ℝ)+1) y):=by
    have E:=cv.2 hn₀ hn₁ (sub_nonneg.mpr hδ1) hδ (by ring)
    change Real.log (normalizedLampertiProduct H ((1-δ)*(n:ℝ)+δ*((n:ℝ)+1)) y)≤_ at E
    rwa [comb] at E
  have hP:0<2-δ:=by linarith
  have eqW:(1/(2-δ))*κ+((1-δ)/(2-δ))*((n:ℝ)+2)=(n:ℝ)+1:=by
    field_simp [ne_of_gt hP]
    dsimp [δ]
    ring
  have eqSum:1/(2-δ)+(1-δ)/(2-δ)=1:=by field_simp [ne_of_gt hP];ring
  have Bcv:=cv.2 hk hn₂ (by positivity :0≤1/(2-δ)) (div_nonneg (sub_nonneg.mpr hδ1) hP.le) eqSum
  change Real.log (normalizedLampertiProduct H ((1/(2-δ))*κ+((1-δ)/(2-δ))*((n:ℝ)+2)) y)≤_ at Bcv
  rw [eqW] at Bcv
  have lower:(2-δ)*Real.log (normalizedLampertiProduct H ((n:ℝ)+1) y)-
      (1-δ)*Real.log (normalizedLampertiProduct H ((n:ℝ)+2) y)≤Real.log (normalizedLampertiProduct H κ y):=by
    have D:Real.log (normalizedLampertiProduct H ((n:ℝ)+1) y)≤
        (1/(2-δ))*Real.log (normalizedLampertiProduct H κ y)+
        ((1-δ)/(2-δ))*Real.log (normalizedLampertiProduct H ((n:ℝ)+2) y):=Bcv
    have E:Real.log (normalizedLampertiProduct H ((n:ℝ)+1) y)≤
        (Real.log (normalizedLampertiProduct H κ y)+(1-δ)*Real.log (normalizedLampertiProduct H ((n:ℝ)+2) y))/(2-δ):=by
      convert D using 1
      ring
    have F:=(le_div_iff₀ hP).mp E
    linarith only [F]
  have huu:Real.log (normalizedLampertiProduct H κ y)≤U-(1+2*κ)*Real.log y:=by
    have E₀:=mul_le_mul_of_nonneg_left A.2 (sub_nonneg.mpr hδ1)
    have E₁:=mul_le_mul_of_nonneg_left B.2 hδ
    have E: (1-δ)*(Real.log b₀-(1+2*(n:ℝ))*Real.log y)+
        δ*(Real.log b₁-(1+2*((n:ℝ)+1))*Real.log y)=U-(1+2*κ)*Real.log y:=by
      dsimp [U,δ]
      ring
    linarith only [upper,E₀,E₁,E]
  have hll:L-(1+2*κ)*Real.log y≤Real.log (normalizedLampertiProduct H κ y):=by
    have E₁:=mul_le_mul_of_nonneg_left B.1 hP.le
    have E₂:=mul_le_mul_of_nonneg_left C.2 (sub_nonneg.mpr hδ1)
    have E:(2-δ)*(Real.log l₁-(1+2*((n:ℝ)+1))*Real.log y)-
      (1-δ)*(Real.log b₂-(1+2*((n:ℝ)+2))*Real.log y)=L-(1+2*κ)*Real.log y:=by
      dsimp [L,δ]
      ring
    linarith only [lower,E₁,E₂,E]
  rw [hY]
  constructor
  · apply (Real.log_le_log_iff (by positivity) (hPos κ hκ.le)).mp
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hyp _)),
      Real.log_exp,Real.log_rpow hyp]
    linarith only [hll]
  · apply (Real.log_le_log_iff (hPos κ hκ.le) (by positivity)).mp
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hyp _)),
      Real.log_exp,Real.log_rpow hyp]
    linarith only [huu]

/-- Main strict survival and monotonicity now need only the cited Gaussian
comparison and the actual process rate identity, not an assumed spectral
tail or Stirling estimate. -/
theorem actual_fractional_integration_strict_monotonicity_relative_euler
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (M:MolchanRateInput P Q c)
    {H α₁ α₂:ℝ} (hH:0<H) (hH':H<1) (hα:1-H<α₁) (hstrict:α₁<α₂) :
    ∃ θ₁ θ₂:ℝ, 0<θ₂ ∧ θ₂<θ₁ ∧
      HasUnitWallRate Q α₁ H θ₁ ∧ HasUnitWallRate Q α₂ H θ₂ :=
  actual_fractional_integration_strict_monotonicity_relative G actual_stirling_tails_of_euler_product M hH hH' hα hstrict

theorem actual_integrated_complementary_strict_wall_relative_euler
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (M:MolchanRateInput P Q c)
    {H:ℝ} (hH:0<H) (hH':H<1/2) :
    ∃ θ₁ θ₂:ℝ, 0<θ₂ ∧ θ₂<θ₁ ∧
      HasUnitWallRate Q 2 H θ₁ ∧ HasUnitWallRate Q 2 (1-H) θ₂ :=
  actual_integrated_complementary_strict_wall_relative G actual_stirling_tails_of_euler_product M hH hH'

theorem actual_disproof_symmetric_molchan_khokhlov_relative_euler
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (M:MolchanRateInput P Q c)
    {H:ℝ} (hH:0<H) (hH':H<1/2) :
    ¬ (HasUnitWallRate Q 2 H (H*(1-H)) ∧ HasUnitWallRate Q 2 (1-H) ((1-H)*(1-(1-H)))) :=
  actual_disproof_symmetric_molchan_khokhlov_relative G actual_stirling_tails_of_euler_product M hH hH'

theorem actual_integrated_weak_complementary_rates_relative_euler
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    {Strict Weak:ℝ→ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (M:MolchanRateInput P Q c)
    (W:IntegratedWallInput Q Strict Weak) {H:ℝ} (hH:0<H) (hH':H<1/2) :
    ∃ θ₁ θ₂:ℝ,0<θ₂ ∧ θ₂<θ₁ ∧
      HasScalarWallRate (fun T=>Weak H T 1) θ₁ ∧
      HasScalarWallRate (fun T=>Weak (1-H) T 1) θ₂ :=
  actual_integrated_weak_complementary_rates_relative G actual_stirling_tails_of_euler_product M W hH hH'

theorem actual_weak_molchan_khokhlov_disproof_relative_euler
    {P:(ℝ→ℝ)→ℝ→ℝ} {Q:ℝ→ℝ→ℝ→ℝ} {c:ℝ→ℝ→ℝ}
    {Strict Weak:ℝ→ℝ→ℝ→ℝ}
    (G:GaussianPersistenceInput P) (M:MolchanRateInput P Q c)
    (W:IntegratedWallInput Q Strict Weak) {H:ℝ} (hH:0<H) (hH':H<1/2) :
    ¬ (HasScalarWallRate (fun T=>Weak H T 1) (H*(1-H)) ∧
      HasScalarWallRate (fun T=>Weak (1-H) T 1) ((1-H)*(1-(1-H)))) :=
  actual_weak_molchan_khokhlov_disproof_relative G actual_stirling_tails_of_euler_product M W hH hH'

end
end IntegratedFBM
#print axioms IntegratedFBM.actual_stirling_tails_of_euler_product
#print axioms IntegratedFBM.actual_fractional_integration_strict_monotonicity_relative_euler
#print axioms IntegratedFBM.actual_integrated_complementary_strict_wall_relative_euler
#print axioms IntegratedFBM.actual_disproof_symmetric_molchan_khokhlov_relative_euler
#print axioms IntegratedFBM.actual_integrated_weak_complementary_rates_relative_euler
#print axioms IntegratedFBM.actual_weak_molchan_khokhlov_disproof_relative_euler
