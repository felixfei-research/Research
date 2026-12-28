import OseenActualFlatAveraging
open Real
noncomputable section
namespace OseenRecovery

def flatBound (K : ℝ) : ℝ := (2+3*K)^2+8*(1+K+K^2)^2+4

theorem flatBound_nonneg (K : ℝ) : 0≤flatBound K := by unfold flatBound; positivity

theorem actualFlatBound (K a d b ξ : ℝ) (hK : 0≤K)
    (ha : |a|≤K) (hd : |d|≤K) (hb : |b|≤K) :
    |flatProfile a d b ξ| ≤ flatBound K := by
  let y := a*Real.cos ξ
  let s := 2*Real.cos y+d*Real.cos ξ*Real.sin y+2*b*Real.cos (2*ξ)
  let v := Real.sin y-d*Real.cos ξ*Real.cos y-a*b*Real.sin ξ*Real.sin (2*ξ)
  have hs0 : |2*Real.cos y|≤2 := by rw [abs_mul]; norm_num; exact Real.abs_cos_le_one _
  have hs1 : |d*Real.cos ξ*Real.sin y| ≤ K := by
    simp only [abs_mul]
    calc
      _ ≤ K*1*1 := by gcongr <;> first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _
      _ = _ := by ring
  have hs2 : |2*b*Real.cos (2*ξ)|≤2*K := by
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _ ≤ 2*K*1 := by gcongr; exact Real.abs_cos_le_one _
      _ = _ := by ring
  have hs : |s|≤2+3*K := by
    dsimp [s]
    calc
      _ ≤ |2*Real.cos y+d*Real.cos ξ*Real.sin y|+|2*b*Real.cos (2*ξ)| := abs_add_le _ _
      _ ≤ (|2*Real.cos y|+|d*Real.cos ξ*Real.sin y|)+|2*b*Real.cos (2*ξ)| :=
        add_le_add_right (abs_add_le _ _) _
      _ ≤ (2+K)+2*K := add_le_add (add_le_add hs0 hs1) hs2
      _ = _ := by ring
  have hv1 : |d*Real.cos ξ*Real.cos y| ≤ K := by
    simp only [abs_mul]
    calc
      _ ≤ K*1*1 := by gcongr <;> exact Real.abs_cos_le_one _
      _ = _ := by ring
  have hv2 : |a*b*Real.sin ξ*Real.sin (2*ξ)| ≤ K^2 := by
    simp only [abs_mul]
    calc
      _ ≤ K*K*1*1 := by gcongr <;> exact Real.abs_sin_le_one _
      _ = _ := by ring
  have hv : |v|≤1+K+K^2 := by
    dsimp [v]
    calc
      _ ≤ |Real.sin y-d*Real.cos ξ*Real.cos y|+|a*b*Real.sin ξ*Real.sin (2*ξ)| := abs_sub _ _
      _ ≤ (|Real.sin y|+|d*Real.cos ξ*Real.cos y|)+|a*b*Real.sin ξ*Real.sin (2*ξ)| :=
        add_le_add_right (abs_sub _ _) _
      _ ≤ _ := add_le_add (add_le_add (Real.abs_sin_le_one _) hv1) hv2
  have hss : s^2≤(2+3*K)^2 := by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hvv : v^2≤(1+K+K^2)^2 := by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  change |s^2+8*v^2-4| ≤ flatBound K
  have hn : 0≤s^2+8*v^2 := by positivity
  calc
    _ ≤ |s^2+8*v^2|+|(4:ℝ)| := abs_sub _ _
    _ = s^2+8*v^2+4 := by rw [abs_of_nonneg hn,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    _ ≤ _ := by unfold flatBound; linarith

#print axioms actualFlatBound
end OseenRecovery
