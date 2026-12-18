import SpanTauber
import Mathlib.Data.Rat.Cast.Order
open Set Filter Topology
namespace SpanRanking

noncomputable def rankScale (n : ℕ) : ℝ := (n:ℝ)+1
theorem rankScale_pos (n : ℕ) : 0<rankScale n := by unfold rankScale; positivity

noncomputable def threshold (x : ℝ) (n : ℕ) : ℝ := x/(rankScale n)^2

theorem threshold_pos {x : ℝ} (hx : 0<x) (n : ℕ) : 0<threshold x n :=
  div_pos hx (sq_pos_of_pos (rankScale_pos n))

theorem rank_strict_test (l : RankedLengths) {x : ℝ} (hx : 0<x) (n : ℕ) :
    x < (rankScale n)^2*l.value n ↔ 1≤(count l (threshold x n):ℝ)/(rankScale n) := by
  have h : 0<(rankScale n)^2 := sq_pos_of_pos (rankScale_pos n)
  rw [le_div_iff₀ (rankScale_pos n)]
  have H : (1:ℝ)*rankScale n ≤ (count l (threshold x n):ℝ) ↔ n<count l (threshold x n) := by
    rw [one_mul]
    unfold rankScale
    norm_cast
  rw [H,count_mem_iff l (threshold_pos hx n)]
  unfold threshold
  rw [div_lt_iff₀ h,mul_comm]

theorem inverse_ranks_path (l : RankedLengths) (s : ℕ→ℕ) {B : ℝ} (hB : 0<B)
    (h : ∀ (x : ℚ),0<x → Tendsto
      (fun n=>Real.sqrt (threshold (x:ℝ) (s n))*(count l (threshold (x:ℝ) (s n)):ℝ))
      atTop (𝓝 (B/2))) :
    Tendsto (fun n=>(rankScale (s n))^2*l.value (s n)) atTop (𝓝 ((B/2)^2)) := by
  let F := fun n=>(rankScale (s n))^2*l.value (s n)
  have hRatio (x : ℚ) (hx : 0<x) : Tendsto
      (fun n=>(count l (threshold (x:ℝ) (s n)):ℝ)/rankScale (s n)) atTop
      (𝓝 ((B/2)/Real.sqrt (x:ℝ))) := by
    have hx' : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
    have hh := (h x hx).div_const (Real.sqrt (x:ℝ))
    apply hh.congr'
    refine Eventually.of_forall (fun n=>?_ )
    unfold threshold
    dsimp only
    rw [Real.sqrt_div hx'.le,Real.sqrt_sq (rankScale_pos _).le]
    field_simp [(Real.sqrt_pos.mpr hx').ne',(rankScale_pos (s n)).ne']
  have hLower (x : ℚ) (hx : 0<x) (hxB : (x:ℝ)<(B/2)^2) :
      ∀ᶠ n in atTop,(x:ℝ)<F n := by
    have hx' : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
    have hs := Real.sq_sqrt hx'.le
    have hq : 1<(B/2)/Real.sqrt (x:ℝ) := by
      apply (lt_div_iff₀ (Real.sqrt_pos.mpr hx')).2
      rw [one_mul]
      nlinarith [Real.sqrt_nonneg (x:ℝ)]
    filter_upwards [(hRatio x hx).eventually_const_lt hq] with n hn
    exact (rank_strict_test l hx' (s n)).2 hn.le
  have hUpper (x : ℚ) (hx : 0<x) (hBx : (B/2)^2<(x:ℝ)) :
      ∀ᶠ n in atTop,F n≤(x:ℝ) := by
    have hx' : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
    have hs := Real.sq_sqrt hx'.le
    have hq : (B/2)/Real.sqrt (x:ℝ)<1 := by
      apply (div_lt_one (Real.sqrt_pos.mpr hx')).2
      nlinarith [Real.sqrt_nonneg (x:ℝ)]
    filter_upwards [(hRatio x hx).eventually_lt_const hq] with n hn
    exact le_of_not_gt (fun hh=>not_le_of_gt hn ((rank_strict_test l hx' (s n)).1 hh))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hV : 0<(B/2)^2 := by positivity
  obtain ⟨a,ha1,ha2⟩ := exists_rat_btwn (max_lt (by linarith : (B/2)^2-ε<(B/2)^2) hV)
  obtain ⟨b,hb1,hb2⟩ := exists_rat_btwn (by linarith : (B/2)^2<(B/2)^2+ε)
  have ha0 : (0:ℝ)<(a:ℝ) := (le_max_right _ _).trans_lt ha1
  have hb0 : (0:ℝ)<(b:ℝ) := hV.trans hb1
  filter_upwards [hLower a (by exact_mod_cast ha0) ha2,hUpper b (by exact_mod_cast hb0) hb1] with n hl hu
  change dist (F n) ((B/2)^2)<ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [ha1,le_max_left ((B/2)^2-ε) 0]

end SpanRanking
