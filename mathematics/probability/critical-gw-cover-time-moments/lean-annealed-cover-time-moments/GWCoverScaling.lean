import GWActualCoverLaw

open scoped BigOperators ENNReal
open Finset SimpleGraph GWFringe MeasureTheory Set
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

def continuousCover {n : ℕ} (x : Word n) (v : ℝ) : ℝ :=
  wordCoverNumber x ⌊v * Real.sqrt (n+1:ℕ)⌋₊

theorem actual_cover_scale_bound {n : ℕ} (p : ℕ→ℝ≥0∞)
    (hp : ∑' j,p j=1) (hn : totalMass (n:=n) p≠0)
    (K : ℝ) (hK : 0≤K)
    (hTall : ∀ r : ℕ, 1≤r → r*r≤n+1 →
      (∫⁻ x, ((wordTall x r).card:ℝ≥0∞) ∂treeLaw (n:=n) p) ≤ ENNReal.ofReal (K*(n+1:ℕ)/r))
    (j : ℕ) :
    (∫⁻ x, ENNReal.ofReal (continuousCover x ((1/4:ℝ)^j)) ∂treeLaw (n:=n) p) ≤
      ENNReal.ofReal (17+32*K) * 16^j := by
  letI := treeLaw_isProbability p hp hn
  let N : ℝ := ((n+1:ℕ):ℝ)
  let s : ℝ := (1/4:ℝ)^j*Real.sqrt N
  let C := (17+32*K:ℝ)
  have hN : 0<N := by dsimp [N]; positivity
  have hs : 0<s := by dsimp [s]; positivity
  have hsN : s≤Real.sqrt N := by
    unfold s
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hScale : s^2 * (16:ℝ)^j=N := by
    dsimp [s]
    rw [mul_pow,Real.sq_sqrt hN.le,←pow_mul,show j*2=2*j by omega,pow_mul]
    calc
      _ = N * (((1/4:ℝ)^2)^j*16^j) := by ring
      _ = _ := by rw [←mul_pow]; norm_num
  have hC : 0≤C := by dsimp [C]; linarith
  have hPow : 1≤(16:ℝ)^j := one_le_pow₀ (by norm_num)
  have hCast : ENNReal.ofReal (C*(16:ℝ)^j)=ENNReal.ofReal C*(16:ℝ≥0∞)^j := by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (by norm_num : 0≤(16:ℝ))]
    norm_num
  rw [←hCast]
  change (∫⁻ x : Word n, ENNReal.ofReal (wordCoverNumber x ⌊s⌋₊ : ℝ) ∂treeLaw p)≤_
  simp_rw [ENNReal.ofReal_natCast]
  by_cases h4 : s<4
  · have hsmall : N≤C*(16:ℝ)^j := by
      have hS : s^2≤16 := by nlinarith
      have hM := mul_le_mul_of_nonneg_right hS (show 0≤(16:ℝ)^j by positivity)
      rw [hScale] at hM
      have hCa : 16≤C := by dsimp [C]; linarith
      exact hM.trans (mul_le_mul_of_nonneg_right hCa (by positivity))
    calc
      _ ≤ ∫⁻ _ : Word n, ((n+1:ℕ):ℝ≥0∞) ∂treeLaw p :=
        lintegral_mono fun x=>by exact_mod_cast wordCoverNumber_le_size x ⌊s⌋₊
      _ = ((n+1:ℕ):ℝ≥0∞) := by simp
      _ ≤ _ := by
        rw [←ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hsmall
  · let r := ⌊s/2⌋₊
    have hr' : (r:ℝ)≤s/2 := Nat.floor_le (by positivity)
    have hr'' : s/2<(r:ℝ)+1 := Nat.lt_floor_add_one _
    have hrR : s/4≤(r:ℝ) := by linarith
    have hr : 1≤r := by exact_mod_cast (show (1:ℝ)≤(r:ℝ) by linarith)
    have hrp : 0<(r:ℝ) := by positivity
    have hrn : r*r≤n+1 := by
      have hs' : (r:ℝ)≤Real.sqrt N := by linarith
      have hx := Real.sq_sqrt hN.le
      exact_mod_cast (show (r:ℝ)*(r:ℝ)≤((n+1:ℕ):ℝ) from by dsimp [N] at hx; nlinarith)
    have hrf : 2*r≤⌊s⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith
    have hcap : (1:ℝ)+2*(K*N/r)/r ≤ C*(16:ℝ)^j := by
      have hsP : 0<(16:ℝ)^j := by positivity
      have hb : s^2≤16*(r:ℝ)^2 := by nlinarith
      have hc : N≤16*(r:ℝ)^2*(16:ℝ)^j := by
        rw [←hScale]
        exact mul_le_mul_of_nonneg_right hb hsP.le
      have hd : N/((r:ℝ)^2)≤16*(16:ℝ)^j := by
        apply (div_le_iff₀ (by positivity : 0<(r:ℝ)^2)).mpr
        nlinarith
      have hh := mul_le_mul_of_nonneg_left hd (show 0≤2*K by positivity)
      calc
        _ = 1+2*K*(N/(r:ℝ)^2) := by ring
        _ ≤ C*(16:ℝ)^j := by dsimp [C]; nlinarith
    calc
      _ ≤ ∫⁻ x : Word n, (wordCoverNumber x (2*r):ℝ≥0∞) ∂treeLaw p :=
        lintegral_mono fun x=>by exact_mod_cast wordCoverNumber_antitone x hrf
      _ ≤ 1 + 2 * ENNReal.ofReal (K*N/r)/r :=
        expected_cover_from_tall p (by omega) (hTall r hr hrn) hp hn
      _ ≤ _ := by
        have hr0 : 0≤(r:ℝ) := hrp.le
        have H : ENNReal.ofReal ((1:ℝ)+2*(K*N/r)/r) =
            1 + 2 * ENNReal.ofReal (K*N/r)/r := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,
            ENNReal.ofReal_div_of_pos hrp,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_natCast]
          norm_num
        rw [←H]
        exact ENNReal.ofReal_le_ofReal hcap

#print axioms actual_cover_scale_bound
end GWCover
