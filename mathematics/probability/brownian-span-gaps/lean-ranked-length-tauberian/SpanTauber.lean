import SpanCount
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
open Set Filter Topology
namespace SpanRanking

noncomputable def stepFrac (k : ℕ) : ℝ := (1/2:ℝ)^(k+1)

theorem stepFrac_pos (k) : 0<stepFrac k := by unfold stepFrac; positivity
theorem stepFrac_lt_one (k) : stepFrac k<1 := by
  unfold stepFrac
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
theorem stepFrac_zero : Tendsto stepFrac atTop (𝓝 0) := by
  let h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  exact h.comp (tendsto_add_atTop_nat 1)

theorem trunc_to_count_path (l : RankedLengths) (t : ℕ→ℝ) (B : ℝ)
    (ht : ∀ n,0<t n)
    (h0 : Tendsto (fun n=>truncatedMass l (t n)/Real.sqrt (t n)) atTop (𝓝 B))
    (hp : ∀ k,Tendsto (fun n=>truncatedMass l ((1+stepFrac k)*t n)/
      Real.sqrt ((1+stepFrac k)*t n)) atTop (𝓝 B))
    (hm : ∀ k,Tendsto (fun n=>truncatedMass l ((1-stepFrac k)*t n)/
      Real.sqrt ((1-stepFrac k)*t n)) atTop (𝓝 B)) :
    Tendsto (fun n=>Real.sqrt (t n)*(count l (t n):ℝ)) atTop (𝓝 (B/2)) := by
  let Lower (k n : ℕ) := (truncatedMass l ((1+stepFrac k)*t n)-truncatedMass l (t n))/
    (stepFrac k * Real.sqrt (t n))
  let Upper (k n : ℕ) := (truncatedMass l (t n)-truncatedMass l ((1-stepFrac k)*t n))/
    (stepFrac k * Real.sqrt (t n))
  have hBnd (k n) : Lower k n≤Real.sqrt (t n)*(count l (t n):ℝ) ∧
      Real.sqrt (t n)*(count l (t n):ℝ)≤Upper k n := by
    have h := truncated_count_bounds l (ht n) (mul_pos (stepFrac_pos k) (ht n))
      ((mul_lt_iff_lt_one_left (ht n)).2 (stepFrac_lt_one k))
    have e1 : (1+stepFrac k)*t n=t n+stepFrac k*t n := by ring
    have e2 : (1-stepFrac k)*t n=t n-stepFrac k*t n := by ring
    have hs : (Real.sqrt (t n))^2=t n := Real.sq_sqrt (ht n).le
    unfold Lower Upper
    rw [e1,e2]
    refine ⟨(div_le_iff₀ (mul_pos (stepFrac_pos k) (Real.sqrt_pos.mpr (ht n)))).2 ?_,
      (le_div_iff₀ (mul_pos (stepFrac_pos k) (Real.sqrt_pos.mpr (ht n)))).2 ?_⟩
    · nlinarith [h.1,congrArg (fun a : ℝ=>stepFrac k*(count l (t n):ℝ)*a) hs]
    · nlinarith [h.2,congrArg (fun a : ℝ=>stepFrac k*(count l (t n):ℝ)*a) hs]
  let low (k : ℕ) := B/(Real.sqrt (1+stepFrac k)+1)
  let upp (k : ℕ) := B/(1+Real.sqrt (1-stepFrac k))
  have lowlim (k) : Tendsto (Lower k) atTop (𝓝 (low k)) := by
    have hp1 : 0<1+stepFrac k := by linarith [stepFrac_pos k]
    have hh := (((hp k).const_mul (Real.sqrt (1+stepFrac k))).sub h0).div_const (stepFrac k)
    have hE (n) : Lower k n =
        (Real.sqrt (1+stepFrac k)*(truncatedMass l ((1+stepFrac k)*t n)/Real.sqrt ((1+stepFrac k)*t n))-
          truncatedMass l (t n)/Real.sqrt (t n))/(stepFrac k) := by
      unfold Lower
      rw [Real.sqrt_mul hp1.le]
      field_simp [(Real.sqrt_pos.mpr hp1).ne',(Real.sqrt_pos.mpr (ht n)).ne',(stepFrac_pos k).ne'] <;> ring
    have hL : (Real.sqrt (1+stepFrac k)*B-B)/(stepFrac k)=low k := by
      unfold low
      have hs := Real.sq_sqrt hp1.le
      field_simp [(stepFrac_pos k).ne',show Real.sqrt (1+stepFrac k)+1≠0 by positivity]
      nlinarith [congrArg (fun x : ℝ=>B*x) hs]
    rw [hL] at hh
    exact hh.congr' (Eventually.of_forall (fun n=>(hE n).symm))
  have upplim (k) : Tendsto (Upper k) atTop (𝓝 (upp k)) := by
    have hm1 : 0<1-stepFrac k := sub_pos.mpr (stepFrac_lt_one k)
    have hh := (h0.sub ((hm k).const_mul (Real.sqrt (1-stepFrac k)))).div_const (stepFrac k)
    have hE (n) : Upper k n =
        (truncatedMass l (t n)/Real.sqrt (t n) -
          Real.sqrt (1-stepFrac k)*(truncatedMass l ((1-stepFrac k)*t n)/Real.sqrt ((1-stepFrac k)*t n)))/
        (stepFrac k) := by
      unfold Upper
      rw [Real.sqrt_mul hm1.le]
      field_simp [(Real.sqrt_pos.mpr hm1).ne',(Real.sqrt_pos.mpr (ht n)).ne',(stepFrac_pos k).ne'] <;> ring
    have hU : (B-Real.sqrt (1-stepFrac k)*B)/(stepFrac k)=upp k := by
      unfold upp
      have hs := Real.sq_sqrt hm1.le
      field_simp [(stepFrac_pos k).ne',show 1+Real.sqrt (1-stepFrac k)≠0 by positivity]
      nlinarith [congrArg (fun x : ℝ=>B*x) hs]
    rw [hU] at hh
    exact hh.congr' (Eventually.of_forall (fun n=>(hE n).symm))
  have hll : Tendsto low atTop (𝓝 (B/2)) := by
    have h := (tendsto_const_nhds (x:=B)).div
      ((((tendsto_const_nhds (x:=(1:ℝ))).add stepFrac_zero).sqrt).add (tendsto_const_nhds (x:=(1:ℝ))))
      (by norm_num)
    norm_num [low] at h ⊢
    exact h
  have hul : Tendsto upp atTop (𝓝 (B/2)) := by
    have h := (tendsto_const_nhds (x:=B)).div
      ((tendsto_const_nhds (x:=(1:ℝ))).add
       (((tendsto_const_nhds (x:=(1:ℝ))).sub stepFrac_zero).sqrt)) (by norm_num)
    norm_num [upp] at h ⊢
    exact h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hkL,hkU⟩ :=
    ((hll.eventually_const_lt (by linarith : B/2-ε< B/2)).and
      (hul.eventually_lt_const (by linarith : B/2<B/2+ε))).exists
  filter_upwards [(lowlim k).eventually_const_lt hkL,(upplim k).eventually_lt_const hkU] with n hl hn
  obtain ⟨h1,h2⟩ := hBnd k n
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end SpanRanking
