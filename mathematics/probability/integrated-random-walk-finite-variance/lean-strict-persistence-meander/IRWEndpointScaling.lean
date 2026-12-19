import IRWEndpointKernel
open Set Filter Topology MeasureTheory
open scoped Topology ENNReal
namespace IRWHarmonic

noncomputable def splitTime (ε : ℝ) (n : ℕ) := ⌊ε*(n:ℝ)⌋₊
def compactCut (δ L : ℝ) : Set State := Icc δ (L+1) ×ˢ Icc (-L) L

lemma compactCut_compact (δ L : ℝ) : IsCompact (compactCut δ L) :=
  isCompact_Icc.prod isCompact_Icc

lemma splitTime_tendsto (ε : ℝ) (he : 0<ε) : Tendsto (splitTime ε) atTop atTop :=
  tendsto_nat_floor_mul_atTop ε he

lemma splitTime_le_half {ε : ℝ} (he : 0≤ε) (heh : ε≤1/2) (n : ℕ) :
    (splitTime ε n:ℝ) ≤ (n:ℝ)/2 := by
  exact (Nat.floor_le (mul_nonneg he (Nat.cast_nonneg n))).trans
    (by simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right heh (Nat.cast_nonneg n))

lemma splitTime_le {ε : ℝ} (he : 0≤ε) (heh : ε≤1/2) (n : ℕ) : splitTime ε n≤n := by
  have h := (splitTime_le_half he heh n).trans (half_le_self (Nat.cast_nonneg n))
  exact_mod_cast h

lemma splitTime_quotient (ε : ℝ) (he : 0≤ε) :
    Tendsto (fun n : ℕ => (splitTime ε n:ℝ)/(n:ℝ)) atTop (𝓝 ε) :=
  (tendsto_nat_floor_mul_div_atTop he).comp tendsto_natCast_atTop_atTop

lemma splitTime_relative_quarterScale (ε : ℝ) (he : 0<ε) :
    Tendsto (fun n : ℕ => quarterScale (n:ℝ)/quarterScale (splitTime ε n:ℝ))
      atTop (𝓝 (quarterScale ε)⁻¹) := by
  have h := (quarterScale_continuous.continuousAt.tendsto.comp (splitTime_quotient ε he.le)).inv₀ (quarterScale_pos he).ne'
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Function.comp_apply,quarterScale_div (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rw [inv_div]

lemma remaining_quarter_bound {ε : ℝ} (he : 0≤ε) (heh : ε≤1/2)
    {n : ℕ} (_hn : 0<n) :
    quarterScale (n:ℝ)≤2*quarterScale ((n-splitTime ε n:ℕ):ℝ) := by
  have h := splitTime_le_half he heh n
  have h' : (n:ℝ)≤2*((n-splitTime ε n:ℕ):ℝ) := by rw [Nat.cast_sub (splitTime_le he heh n)]; linarith
  have ht := quarterScale_mono h'
  rw [quarterScale_mul (by norm_num) (Nat.cast_nonneg _)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (show quarterScale 2≤2 by apply le_trans (quarterScale_mono (show (2:ℝ)≤16 by norm_num)); norm_num [quarterScale])
    (quarterScale_nonneg _))

lemma scaledState_coordinates (z : State) {k : ℕ} (hk : 0<k) :
    z.1=(Real.sqrt (k:ℝ))^3*(scaledState (k:ℝ) z).1 ∧
    z.2=(Real.sqrt (k:ℝ))*(scaledState (k:ℝ) z).2 := by
  have h := (Real.sqrt_pos.mpr (show 0<(k:ℝ) by exact_mod_cast hk)).ne'
  unfold scaledState scaleBy
  dsimp
  constructor <;> field_simp [h]

lemma radius_pow_six (z : State) : radius z^6=1+z.1^2+z.2^6 := by
  unfold radius
  rw [←Real.rpow_mul_natCast (by positivity : 0≤1+z.1^2+z.2^6)]
  norm_num

lemma compact_cut_radius_ratio {δ L : ℝ} (hδ : 0≤δ) (hL : 1≤L)
    {k : ℕ} (hk : 0<k) {z : State} (hz : scaledState (k:ℝ) z∈compactCut δ L) :
    rootRadius z ≤ Real.sqrt (L+2)*quarterScale k := by
  let s := Real.sqrt (k:ℝ)
  have hs : 1≤s := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk.ne'))
  have hs0 : 0≤s := (by norm_num : (0:ℝ)≤1).trans hs
  have hC : 0≤L+2 := by linarith
  have hxy := scaledState_coordinates z hk
  have hA : |(scaledState (k:ℝ) z).1|≤L+1 :=
    abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2⟩
  have hV : |(scaledState (k:ℝ) z).2|≤L := abs_le.mpr hz.2
  have ha : |z.1|≤s^3*(L+1) := by
    rw [hxy.1,abs_mul,abs_of_nonneg (pow_nonneg hs0 _)]
    exact mul_le_mul_of_nonneg_left hA (pow_nonneg hs0 _)
  have hv : |z.2|≤s*L := by
    rw [hxy.2,abs_mul,abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left hV hs0
  have h1 : 1≤s^6 := one_le_pow₀ hs
  have h2 := pow_le_pow_left₀ (abs_nonneg z.1) ha 2
  have h3 := pow_le_pow_left₀ (abs_nonneg z.2) hv 6
  rw [sq_abs,mul_pow,←pow_mul] at h2
  have hz6 : 0≤z.2^6 := by positivity
  rw [←abs_pow,abs_of_nonneg hz6,mul_pow] at h3
  have hBudget : (1+(L+1)^2+L^6)≤(L+2)^6 := by
    have h0 : 0≤L := by linarith
    have hL2 : 0≤L^2 := sq_nonneg _
    have hL3 : 0≤L^3 := pow_nonneg h0 _
    have hL4 : 0≤L^4 := pow_nonneg h0 _
    have hL5 : 0≤L^5 := pow_nonneg h0 _
    nlinarith only [h0,hL2,hL3,hL4,hL5]
  have hsum : radius z^6≤((L+2)*s)^6 := by
    have hx := mul_le_mul_of_nonneg_right hBudget (pow_nonneg hs0 6)
    rw [radius_pow_six,mul_pow]
    norm_num at h2
    nlinarith only [h1,h2,h3,hx]
  have hRad : radius z≤(L+2)*s :=
    le_of_pow_le_pow_left₀ (show (6:ℕ)≠0 by decide) (mul_nonneg hC hs0) hsum
  unfold rootRadius quarterScale
  rw [←Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hRad).trans_eq (Real.sqrt_mul hC s)

lemma compact_cut_exits_any_fixed_ball {δ L R : ℝ} (hδ : 0<δ) (hR : 1≤R) :
    ∀ᶠ k : ℕ in atTop, ∀ z, scaledState (k:ℝ) z∈compactCut δ L → z∉ball R := by
  have hNat : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hR0 : 0<R := by linarith
  filter_upwards [hNat.eventually_gt_atTop (max 1 ((R^3/δ+1)^2))] with k hk z hz
  have hk₁ : 1<(k:ℝ) := (le_max_left _ _).trans_lt hk
  have hk0 : 0<k := by exact_mod_cast ((zero_lt_one : (0:ℝ)<1).trans hk₁)
  have hRδ : 0≤R^3/δ+1 := by positivity
  have hs : R^3/δ+1<Real.sqrt (k:ℝ) :=
    (Real.lt_sqrt hRδ).mpr ((le_max_right _ _).trans_lt hk)
  have hs₁ : 1≤Real.sqrt (k:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by simpa using hk₁.le)
  have hs₃ : Real.sqrt (k:ℝ)≤(Real.sqrt (k:ℝ))^3 := by
    nlinarith only [Real.sqrt_nonneg (k:ℝ),hs₁,mul_nonneg (sub_nonneg.mpr hs₁)
      (show 0≤(Real.sqrt (k:ℝ))^2+Real.sqrt (k:ℝ) by positivity)]
  have ha : R^3<z.1 := by
    have hh := mul_lt_mul_of_pos_right hs hδ
    have hi := mul_le_mul_of_nonneg_right hs₃ hδ.le
    have hl := mul_le_mul_of_nonneg_left hz.1.1 (pow_nonneg (Real.sqrt_nonneg (k:ℝ)) 3)
    rw [←(scaledState_coordinates z hk0).1] at hl
    have hd := div_mul_cancel₀ (R^3) hδ.ne'
    nlinarith only [hh,hi,hl,hd,hδ]
  intro hball
  have hpow := pow_le_pow_left₀ (show 0≤radius z from (zero_le_one.trans (radius_one z))) hball 6
  have hsq := pow_lt_pow_left₀ ha (pow_nonneg hR0.le _) (show (2:ℕ)≠0 by decide)
  rw [←pow_mul] at hsq
  rw [radius_pow_six] at hpow
  norm_num at hsq
  linarith [show 0≤z.2^6 by positivity]

end IRWHarmonic
