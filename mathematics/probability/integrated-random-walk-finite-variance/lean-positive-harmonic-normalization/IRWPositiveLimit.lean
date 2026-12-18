import IRWReachable
import IRWHarmonicLimit
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace IRWHarmonic

theorem actual_window_growth {z q : State} (hz : z∈positiveSector)
    {b B : ℝ} (hb : 0<b) (hB : b≤B) {n : ℕ} (hn : 0<n)
    (hq : q∈window z b B n) :
    let A := z.1+z.2+B+1
    let N := (n:ℝ)
    1≤A ∧ 0<q.1 ∧ 0<q.2 ∧
      b*N≤q.2 ∧ q.1≤A*N^2 ∧ b*N≤radius q ∧ radius q≤2*A*N := by
  let A := z.1+z.2+B+1
  let N := (n:ℝ)
  have hN : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n from hn)
  have hN0 : 0≤N := by linarith
  have hA : 1≤A := by dsimp [A]; linarith [hz.1,hz.2,hb.le.trans hB]
  have hA0 : 0≤A := by linarith
  have hQ := window_positive hz hb n hq
  rcases hq with ⟨_,ha,hv,hv'⟩
  have hvr : b*N≤q.2 := by linarith [hz.2]
  have hV : q.2≤A*N := by
    refine hv'.trans ?_
    dsimp [A]
    nlinarith [mul_nonneg (show 0≤N-1 by linarith) hz.2.le,mul_nonneg hN0 hz.1.le]
  have hH : q.1≤A*N^2 := by
    refine ha.trans ?_
    dsimp [A]
    have pN : 1≤N^2 := one_le_pow₀ hN
    nlinarith [mul_nonneg (show 0≤N^2-1 by linarith) hz.1.le,
      mul_nonneg (show 0≤N^2-N by nlinarith [sq_nonneg (N-1)]) hz.2.le]
  have hRlow := hvr.trans (by simpa [abs_of_pos hQ.2] using radius_velocity_le q)
  have hRup : radius q≤2*A*N := by
    have hQsq := pow_le_pow_left₀ hQ.1.le hH 2
    have hQ6 := pow_le_pow_left₀ hQ.2.le hV 6
    have hA6 : A^2≤A^6 := pow_le_pow_right₀ hA (by norm_num)
    have hN6 : N^4≤N^6 := pow_le_pow_right₀ hN (by norm_num)
    have hSq : q.1^2≤A^6*N^6 := hQsq.trans <| (by rw [mul_pow,←pow_mul]; exact mul_le_mul hA6 hN6 (by positivity) (by positivity))
    have h6 : q.2^6≤A^6*N^6 := by simpa only [mul_pow] using hQ6
    have h1 : 1≤A^6*N^6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ hN)
    have hR6 : 1+q.1^2+q.2^6≤(2*A*N)^6 := by rw [mul_pow,mul_pow]; norm_num; linarith
    have HR := Real.rpow_le_rpow (by positivity : 0≤1+q.1^2+q.2^6) hR6 (by norm_num : 0≤(1/6:ℝ))
    unfold radius
    refine HR.trans_eq ?_
    rw [←Real.rpow_natCast (2*A*N) 6,←Real.rpow_mul (by positivity : 0≤2*A*N)]
    norm_num
  exact ⟨hA,hQ.1,hQ.2,hvr,hH,hRlow,hRup⟩

namespace KilledEstimates
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {H h : State→ℝ} {d : ℕ→ℝ}
  (hA : KilledEstimates μ H h d)
include hA

theorem V_integrable_iterate (z : State) (n : ℕ) :
    Integrable (V μ H) (killedStep μ n z) := by
  obtain ⟨C,hC,hB⟩ := hA.global_profile_domination
  obtain ⟨_,_,hM⟩ := hA.rootRadiusMoment z
  have hi := ((integrable_const (1:ℝ)).add (hM n).1).const_mul C
  exact hi.mono' hA.V_is_measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v=>
      le_of_tendsto_of_tendsto' (hA.expected_profile_limit v).norm tendsto_const_nhds (hB v))

theorem V_iterate_equal (z : State) (n : ℕ) : expect μ (V μ H) n z=V μ H z := by
  induction n with
  | zero => simp [expect_zero]
  | succ n ih =>
    have hi := hA.V_integrable_iterate z (n+1)
    unfold expect at ih ⊢
    rw [killed_step_other_side] at hi ⊢
    rw [Kernel.integral_comp hi]
    simpa only [hA.actual_V_harmonic] using ih

theorem V_positive_from_mass (z : State) (n : ℕ) (S : Set State)
    (hM : 0<killedStep μ n z S) (hV : ∀ v∈S,0<V μ H v) :
    0<V μ H z := by
  rw [←hA.V_iterate_equal z n]
  unfold expect
  apply (integral_pos_iff_support_of_nonneg (μ:=killedStep μ n z)
    (f:=V μ H) hA.V_nonnegative (hA.V_integrable_iterate z n)).2
  exact hM.trans_le (measure_mono fun x hx=> (hV x hx).ne')

theorem positive_V_sector (hcenter : (∫ x,x ∂μ)=0) (hvar : (∫ x,x^2 ∂μ)=1)
    (hi : Integrable (fun x : ℝ=>x) μ)
    (hSector : ∀ σ>0,σ≤1→∃ η c : ℝ,0<η ∧ 0<c ∧
      ∀ v∈positiveSector,σ*radius v≤v.2→v.1≤η*radius v^3→c*rootRadius v≤H v)
    (z : State) (hz : z∈positiveSector) : 0<V μ H z := by
  obtain ⟨b,B,hb,hB,hI⟩ := positive_increment_interval μ hcenter hvar hi
  let A := z.1+z.2+B+1
  have hA0 : 0<A := by dsimp [A]; linarith [hz.1,hz.2,hb.le.trans hB]
  let σ := b/(2*A)
  have hσ : 0<σ := by dsimp [σ]; positivity
  have hσ1 : σ≤1 := (div_le_iff₀ (by positivity)).2 (by dsimp [A]; linarith [hz.1,hz.2,hb.le.trans hB])
  obtain ⟨η,c,hη,hc,hH⟩ := hSector σ hσ hσ1
  obtain ⟨L,hL,hV⟩ := hA.uniform_abs_deviation (c/4) (by positivity)
  let T := 4*(L+c)/c
  have hT : 0<T := by unfold T; positivity
  let W := max (A/(η*b^3)) (T^2/b)
  obtain ⟨n,hn⟩ := exists_nat_gt W
  have hW : 0≤W := le_trans (by positivity : 0≤A/(η*b^3)) (le_max_left _ _)
  have hn0 : 0<n := by exact_mod_cast hW.trans_lt hn
  have hnR0 : 0<(n:ℝ) := by exact_mod_cast hn0
  have hBig₁ : A/(η*b^3)<n := (le_max_left _ _).trans_lt hn
  have hBig₂ : T^2/b<n := (le_max_right _ _).trans_lt hn
  refine hA.V_positive_from_mass z n (window z b B n) (positive_window_mass μ hz hb hB hI n) ?_
  intro v hv
  have growth := actual_window_growth hz hb hB hn0 hv
  change 1≤A ∧ 0<v.1 ∧ 0<v.2 ∧ b*(n:ℝ)≤v.2 ∧ v.1≤A*(n:ℝ)^2 ∧
    b*(n:ℝ)≤radius v ∧ radius v≤2*A*(n:ℝ) at growth
  rcases growth with ⟨_,h1,h2,hVmin,hHeight,hRmin,hRmax⟩
  have hVR : σ*radius v≤v.2 := (mul_le_mul_of_nonneg_left hRmax hσ.le).trans <|
    (show σ*(2*A*(n:ℝ))=b*n by dsimp [σ]; field_simp).le.trans hVmin
  have hSmall : v.1≤η*radius v^3 := by
    have hj := (div_lt_iff₀ (show 0<η*b^3 by positivity)).1 hBig₁
    have hJ := mul_le_mul_of_nonneg_right hj.le (sq_nonneg (n:ℝ))
    have hJJ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0≤b*(n:ℝ) by positivity) hRmin 3) hη.le
    nlinarith
  have hHL := hH v ⟨h1,h2⟩ hVR hSmall
  have hRoot : T≤rootRadius v := by
    have hh := ((div_lt_iff₀ hb).1 hBig₂).le.trans (by simpa [mul_comm] using hRmin)
    unfold rootRadius
    rw [←Real.sqrt_eq_rpow]
    exact (Real.le_sqrt hT.le (by linarith [radius_one v])).2 hh
  have HE := (neg_abs_le (V μ H v-H v)).trans' (neg_le_neg (hV v))
  have HD := mul_le_mul_of_nonneg_left hRoot hc.le
  have HT : c*T=4*(L+c) := by dsimp [T]; field_simp
  rw [HT] at HD
  nlinarith [root_radius_ge_one v]

theorem increment_integrable_of_variance :
    Integrable (fun x : ℝ=>x) μ := by
  refine ((integrable_const (1:ℝ)).add hA.finiteVariance).mono'
    measurable_id.aestronglyMeasurable (Filter.Eventually.of_forall fun x=>?_ )
  change |x|≤1+x^2
  nlinarith [sq_nonneg (|x|-1/2),sq_abs x]

theorem actual_strict_positive_normalization [IsProbabilityMeasure μ]
    (hcenter : (∫ x,x ∂μ)=0) (hvar : (∫ x,x^2 ∂μ)=1)
    (hSector : ∀ σ>0,σ≤1→∃ η c : ℝ,0<η ∧ 0<c ∧
      ∀ v∈positiveSector,σ*radius v≤v.2→v.1≤η*radius v^3→c*rootRadius v≤H v)
    (z : State) (hz : reachable μ z ∨ z=(0,0)) :
    0<V μ H z ∧
      Tendsto (fun n=>expect μ h n z) atTop (𝓝 (V μ H z)) ∧
      (∫ v,V μ H v ∂killed μ z)=V μ H z := by
  have hi := hA.increment_integrable_of_variance
  have hre : reachable μ z := by
    rcases hz with hre|rfl
    · exact hre
    · obtain ⟨b,B,hb,_,hI⟩ := positive_increment_interval μ hcenter hvar hi
      exact origin_reachable μ hb hI
  obtain ⟨n,hn⟩ := hre
  refine ⟨hA.V_positive_from_mass z n positiveSector hn
    (fun v hv=>hA.positive_V_sector hcenter hvar hi hSector v hv),
    hA.actual_original_profile_limit z,hA.actual_V_harmonic z⟩

end KilledEstimates
end IRWHarmonic
