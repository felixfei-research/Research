import SpanAffineWindow
import SpanLevelMass
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace BrownianSpan

def realLagBoundary (W : ℝ→ℝ) := Subtype.val '' frontier (spanSet W)

noncomputable def marginRadius (r α γ : ℝ) (n : ℕ) :=
  r*Real.exp (-(1+γ)*(n:ℝ)*Real.log 2/(2*α))

theorem marginRadius_tends_to_zero {r α γ : ℝ} (ha : 0<α) (hg : 0<γ) :
    Tendsto (marginRadius r α γ) atTop (𝓝 0) := by
  let k := (1+γ)*Real.log 2/(2*α)
  have hk : 0<k := div_pos (mul_pos (by linarith) (Real.log_pos (by norm_num))) (by positivity)
  have h : Tendsto (fun n : ℕ => (n:ℝ)*(-k)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hk)).congr (fun n=>by change -((n:ℝ)*k)=(n:ℝ)*(-k); ring)
  convert (Real.tendsto_exp_atBot.comp h).const_mul r using 1
  · ext n; dsimp [marginRadius,k,Function.comp_def]; ring_nf
  · ring

theorem affineLag_antilipschitz {A B : ℝ} (hA : A≠0) :
    AntilipschitzWith (|A|⁻¹).toNNReal (affineLag A B) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have hA0 : 0 < |A| := abs_pos.2 hA
  rw [Real.dist_eq,Real.dist_eq,show affineLag A B x-affineLag A B y=A*(x-y) by unfold affineLag; ring,
      abs_mul,Real.coe_toNNReal _ (inv_nonneg.2 hA0.le),← mul_assoc,
      inv_mul_cancel₀ hA0.ne',one_mul]

theorem actual_local_span_lower_bounds {W F : ℝ→ℝ} {A B dlo dhi ja jb l r α γ c H : ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hW : ContinuousOn W timeUnit)
    (D : SignLagWindow W F A B dlo dhi ja jb) (hF : Continuous F)
    (hlo : dlo<l) (hhi : r<dhi) (ha : 0<α) (hg : 0<γ) (hc : 0<c) (hH : 0≤H)
    (hHolder : ∀ x y,|F x-F y|≤H*|x-y|^α)
    {β : ℝ≥0} (hβ : 0<β)
    (hMass : 0<μ univ) (hLevel : ∀ᵐ z ∂μ,z∈Icc l r ∧ F z=0)
    (hEnergy : (∫⁻ z,levelPotential μ β z ∂μ)≠⊤)
    (hOsc : ∀ᵐ z ∂μ, ∀ᶠ n in atTop,∀ pos,oscillatesAt F c γ pos n z) :
    (β:ℝ≥0∞)≤dimH (realLagBoundary W ∩ Ioo ja jb) ∧
    ∃ k R : ℝ, 0<k ∧ 0<R ∧ ∀ᶠ n : ℕ in atTop, ∀ pos,
      k*Real.exp ((β:ℝ)*(n:ℝ)*Real.log 2) ≤
        (Nat.card (LocalLongComponents W pos (|A| * marginRadius R α γ n) ja jb):ℝ)+2 := by
  obtain ⟨N,hN⟩ := finite_energy_uniform_positive_window hF.measurable μ hMass hLevel hEnergy hOsc
  let E := selectedLevelSet F μ β c γ l r N
  have hE : MeasurableSet E := selectedLevelSet_measurable hF.measurable μ β c γ l r N
  have hP (z : ℝ) (hz : z∈E) : levelPotential μ β z ≤ (N+1:ℕ) := hz.2.2.1
  have hchart (z : ℝ) (hz : z∈E) : z∈Ioo dlo dhi :=
    ⟨hlo.trans_le hz.1.1,hz.1.2.trans_lt hhi⟩
  have hzF (z : ℝ) (hz : z∈E) : ∃ v∈frontier (spanSet W),(v:ℝ)=affineLag A B z := by
    refine ⟨D.chart z (hchart z hz),D.actual_frontier_of_oscillation (γ:=γ) hF (hchart z hz) hz.2.1 hc ?_,rfl⟩
    exact eventually_atTop.2 ⟨N,fun n hn=>hz.2.2.2 n hn false⟩
  have hφ : affineLag A B '' E ⊆ realLagBoundary W ∩ Ioo ja jb := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hzF z hz,D.chartInside z (hchart z hz)⟩
  have hdim : (β:ℝ≥0∞)≤dimH E :=
    potential_positive_hausdorff_dimension hβ
      (show (0:ℝ≥0∞)<(N+1:ℕ) by positivity)
      (show ((N+1:ℕ):ℝ≥0∞)≠⊤ by simp)
      hE subset_rfl hN hP
  refine ⟨hdim.trans (((affineLag_antilipschitz (B:=B) D.slope).le_dimH_image E).trans (dimH_mono hφ)),?_⟩
  let R := (c/(2*(H+1)))^(1/α)
  have hR : 0<R := Real.rpow_pos_of_pos (div_pos hc (by linarith)) _
  have hCR : H*R^α≤c/2 := by
    have hw : 0<c/(2*(H+1)) := div_pos hc (by linarith)
    unfold R
    rw [← Real.rpow_mul hw.le,show 1/α*α=1 by field_simp [ha.ne'],Real.rpow_one]
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0<2*(H+1))]
    nlinarith only [hc]
  let k := (μ E).toReal/(N+1)
  have hk : 0<k := div_pos (ENNReal.toReal_pos hN.ne' (measure_ne_top _ _)) (by positivity)
  refine ⟨k,R,hk,hR,?_⟩
  let δ := min (l-dlo) (dhi-r)
  have hd : 0<δ := lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)
  have hsmall : Tendsto (fun n=>dyadicLength n+marginRadius R α γ n) atTop (𝓝 0) := by
    simpa only [zero_add] using dyadicLength_tendsto_zero.add (marginRadius_tends_to_zero (r:=R) ha hg)
  filter_upwards [eventually_ge_atTop N,hsmall.eventually_lt_const hd] with n hn hnδ
  intro pos
  let ρ := marginRadius R α γ n
  have hρ : 0<ρ := mul_pos hR (Real.exp_pos _)
  have hε : 0 < |A| * ρ := mul_pos (abs_pos.2 D.slope) hρ
  have hsv (z : ℝ) (hz : z∈E) : ∃ C : HitComponents W pos (|A| * ρ) ja jb,
      ServesLag A B (dyadicLength n) C.1.1 z := by
    obtain ⟨y,hy,hyz,hs⟩ :=
      actual_oscillation_positive_radius hc ha hH hR hCR hHolder (hz.2.2.2 n hn pos)
    apply D.sign_ball_serves_long_component hF pos hρ hy hyz
    intro w hw
    have hdist : |w-z|<δ := by
      have hdy : |y-z|≤dyadicLength n := by rw [abs_of_neg (sub_neg.2 hyz)]; linarith
      exact (abs_sub_le w y z).trans_lt ((add_le_add hw hdy).trans_lt (by simpa [ρ,add_comm] using hnδ))
    refine ⟨⟨?_,?_⟩,hs w hw⟩
    · have h := (abs_lt.1 hdist).1
      have hd' : δ≤l-dlo := min_le_left _ _
      linarith only [h,hd',hz.1.1]
    · have h := (abs_lt.1 hdist).2
      have hd' : δ≤dhi-r := min_le_right _ _
      linarith only [h,hd',hz.1.2]
  have hcount := lower_actual_component_count hW (NNReal.coe_pos.2 hβ) (dyadicLength_pos n).le hε D.slope
    (show ((N+1:ℕ):ℝ≥0∞)≠⊤ by simp) hE hP pos hzF hsv
  have hRpow := ENNReal.rpow_lt_top_of_nonneg (NNReal.coe_nonneg β) ((show ENNReal.ofReal (dyadicLength n)≠⊤ from ENNReal.ofReal_ne_top))
  have hcount' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨by simp,by norm_num⟩)
      (ENNReal.mul_ne_top (by simp) hRpow.ne)) hcount
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (by simp) (by norm_num), ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,
    ← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (dyadicLength_pos n).le] at hcount'
  have hd' : (dyadicLength n)^(β:ℝ)=Real.exp (-((β:ℝ)*(n:ℝ)*Real.log 2)) := by
    unfold dyadicLength
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring
  rw [hd'] at hcount'
  let v := (β:ℝ)*(n:ℝ)*Real.log 2
  let Q : ℝ := Nat.card (LocalLongComponents W pos (|A| * ρ) ja jb)
  have HH : (μ E).toReal ≤ (Q+2)*(((N:ℝ)+1)*Real.exp (-v)) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Q,v] using hcount'
  have hM := mul_le_mul_of_nonneg_right HH (Real.exp_pos v).le
  have Heq : (Q+2)*(((N:ℝ)+1)*Real.exp (-v))*Real.exp v = (Q+2)*((N:ℝ)+1) := by
    calc
      _ = ((Q+2)*((N:ℝ)+1))*(Real.exp (-v)*Real.exp v) := by ring
      _ = _ := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  rw [Heq] at hM
  unfold k
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<(N:ℝ)+1)]
  exact hM

end BrownianSpan
