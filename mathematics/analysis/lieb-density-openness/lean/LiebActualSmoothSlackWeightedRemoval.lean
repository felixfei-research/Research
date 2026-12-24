import LiebActualSmoothSlackPointwiseRemoval

/-! Literal denominator and smoothing removal in the actual scalar
weighted derivative norm. We use the uniform r-weighted derivative
bound rather than a false unweighted derivative estimate near nodes. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)
def actualUnregularizedSlackValue (δ : ℝ) (r t : ActualPhysicalRootApprox d) (b:Fin 2) (x:E) :=
  if b=0 then slackTheta δ (r.f x) (t.f x) else slackH δ (r.f x) (t.f x)
def actualUnregularizedWeightedJet (δ : ℝ) (r t : ActualPhysicalRootApprox d) (b:Fin 2) (j:J) (x:E) :=
  if b=0 then actualWeightedThetaJet δ r t j x else actualWeightedHJet δ r t j x
def actualSmoothWeightedJet (δ ε κ : ℝ) (r t : ActualPhysicalRootApprox d) (b:Fin 2) (j:J) (x:E) :=
  r.f x*actualSmoothSlackDerivative δ ε κ r t b j x

theorem actual_smooth_slack_weighted_jet_data (δ ε κ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hε : 0<ε) (hκ : 0<κ) (hk : κ≤ε)
    (r t : ActualPhysicalRootApprox d) (hr : ∀ x,0≤r.f x) (b:Fin 2) (j:J) :
    Measurable (actualSmoothWeightedJet δ ε κ r t b j) ∧ MemLp (actualSmoothWeightedJet δ ε κ r t b j) 2 ∧
    (∀ x,r.f x=0→actualSmoothWeightedJet δ ε κ r t b j x=0) := by
  let A x := r.f x*actualSmoothSlackFactorR δ ε κ (r.f x) (t.f x) b
  let B x := r.f x*actualSmoothSlackFactorS δ ε κ (r.f x) (t.f x) b
  have hc := actual_smooth_theta_h_continuous δ ε κ hδ hδ1 hε hκ
  have hR : Continuous (fun p:ℝ×ℝ=>actualSmoothSlackFactorR δ ε κ p.1 p.2 b) := by
    by_cases hb:b=0
    · simpa only [actualSmoothSlackFactorR,if_pos hb] using hc.2.2.1
    · simpa only [actualSmoothSlackFactorR,if_neg hb] using hc.2.2.2.2.1
  have hS : Continuous (fun p:ℝ×ℝ=>actualSmoothSlackFactorS δ ε κ p.1 p.2 b) := by
    by_cases hb:b=0
    · simpa only [actualSmoothSlackFactorS,if_pos hb] using hc.2.2.2.1
    · simpa only [actualSmoothSlackFactorS,if_neg hb] using hc.2.2.2.2.2
  have hAm : Measurable A := r.fMeasure.mul (hR.measurable.comp (r.fMeasure.prodMk t.fMeasure))
  have hBm : Measurable B := r.fMeasure.mul (hS.measurable.comp (r.fMeasure.prodMk t.fMeasure))
  obtain ⟨C,hC,hB⟩ := actual_smooth_theta_h_ordinary_and_weighted_bounds
  have hBt x : ‖A x‖≤C/δ ∧ ‖B x‖≤C/δ := by
    have h := (hB δ ε κ (r.f x) (t.f x) hδ hδ1 hε hκ).2 (hr x) hk
    by_cases hb:b=0
    · simpa only [A,B,actualSmoothSlackFactorR,actualSmoothSlackFactorS,if_pos hb,Real.norm_eq_abs] using And.intro h.1 h.2.1
    · simpa only [A,B,actualSmoothSlackFactorR,actualSmoothSlackFactorS,if_neg hb,Real.norm_eq_abs] using h.2.2
  have h1 := actual_fixed_real_multiplier_memLp volume A (r.df j) hAm.aestronglyMeasurable (r.dfMem j) (C/δ) (fun x=>(hBt x).1)
  have h2 := actual_fixed_real_multiplier_memLp volume B (t.df j) hBm.aestronglyMeasurable (t.dfMem j) (C/δ) (fun x=>(hBt x).2)
  have hEq : actualSmoothWeightedJet δ ε κ r t b j=(fun x=>A x*r.df j x+B x*t.df j x) := by
    funext x
    unfold actualSmoothWeightedJet actualSmoothSlackDerivative A B
    ring
  refine ⟨?_,?_,?_⟩
  · rw [hEq]; exact (hAm.mul (r.dfMeasure j)).add (hBm.mul (t.dfMeasure j))
  · rw [hEq]; exact h1.add h2
  · intro x hx; simp [actualSmoothWeightedJet,hx]

theorem actual_smooth_slack_weighted_removal (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (ε κ : ℕ→ℝ) (hε : ∀ n,0<ε n) (hκ : ∀ n,0<κ n) (hk : ∀ n,κ n≤ε n)
    (hεL : Tendsto ε atTop (𝓝 0)) (hκL : Tendsto κ atTop (𝓝 0))
    (r t : ActualPhysicalRootApprox d) (hr : ∀ x,0≤r.f x) (ht : ∀ x,0≤t.f x)
    (b:Fin 2) (j:J) :
    (∀ᵐ x ∂volume,Tendsto (fun n=>actualSmoothSlackValue δ (ε n) (κ n) r t b x)
      atTop (𝓝 (actualUnregularizedSlackValue δ r t b x))) ∧
    Tendsto (fun n=>∫ x,(actualSmoothWeightedJet δ (ε n) (κ n) r t b j x-actualUnregularizedWeightedJet δ r t b j x)^2) atTop (𝓝 0) := by
  let D n := actualSmoothWeightedJet δ (ε n) (κ n) r t b j
  let D0 := actualUnregularizedWeightedJet δ r t b j
  have hP : ∀ᵐ x ∂volume,Tendsto (fun n=>actualSmoothSlackValue δ (ε n) (κ n) r t b x)
      atTop (𝓝 (actualUnregularizedSlackValue δ r t b x)) ∧ Tendsto (fun n=>D n x) atTop (𝓝 (D0 x)) := by
    filter_upwards [actual_physical_root_jet_locality r j,actual_physical_root_jet_locality t j] with x hx hy
    have h := actual_smooth_slack_scalar_weighted_limits δ hδ hδ1 ε κ hε hκ hεL hκL (r.f x) (t.f x) (r.df j x) (t.df j x) (hr x) (ht x) hx hy
    by_cases hb : b=0
    · exact ⟨by simpa only [actualSmoothSlackValue,actualSmoothSlackFactor,actualUnregularizedSlackValue,if_pos hb] using h.1,
        by simpa only [D,D0,actualSmoothWeightedJet,actualSmoothSlackDerivative,actualSmoothSlackFactorR,actualSmoothSlackFactorS,
          actualUnregularizedWeightedJet,actualWeightedThetaJet,actualPhysicalMinJet,if_pos hb] using h.2.2.1⟩
    · exact ⟨by simpa only [actualSmoothSlackValue,actualSmoothSlackFactor,actualUnregularizedSlackValue,if_neg hb] using h.2.1,
        by simpa only [D,D0,actualSmoothWeightedJet,actualSmoothSlackDerivative,actualSmoothSlackFactorR,actualSmoothSlackFactorS,
          actualUnregularizedWeightedJet,actualWeightedHJet,actualWeightedThetaJet,actualPhysicalMinJet,if_neg hb] using h.2.2.2⟩
  refine ⟨hP.mono (fun _ h=>h.1),?_⟩
  have hDm n : Measurable (D n) := (actual_smooth_slack_weighted_jet_data δ (ε n) (κ n) hδ hδ1 (hε n) (hκ n) (hk n) r t hr b j).1
  have h0 := actual_weighted_slack_jet_data δ r t hδ hδ1 hr ht j
  have hD0 : Measurable D0 := by
    by_cases hb:b=0
    · have he : D0=actualWeightedThetaJet δ r t j := by funext x; simp [D0,actualUnregularizedWeightedJet,hb]
      rw [he]; exact h0.1
    · have he : D0=actualWeightedHJet δ r t j := by funext x; simp [D0,actualUnregularizedWeightedJet,hb]
      rw [he]; exact h0.2.2.1
  obtain ⟨C,hC,hB⟩ := actual_smooth_theta_h_ordinary_and_weighted_bounds
  let M x := (C/δ)*(|r.df j x|+|t.df j x|)
  have hM x : 0≤M x := mul_nonneg (div_nonneg hC hδ.le) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hBd n x : |D n x|≤M x := by
    have h := (hB δ (ε n) (κ n) (r.f x) (t.f x) hδ hδ1 (hε n) (hκ n)).2 (hr x) (hk n)
    have h1 : |r.f x*actualSmoothSlackFactorR δ (ε n) (κ n) (r.f x) (t.f x) b|≤C/δ := by
      by_cases hb:b=0
      · simpa only [actualSmoothSlackFactorR,if_pos hb] using h.1
      · simpa only [actualSmoothSlackFactorR,if_neg hb] using h.2.2.1
    have h2 : |r.f x*actualSmoothSlackFactorS δ (ε n) (κ n) (r.f x) (t.f x) b|≤C/δ := by
      by_cases hb:b=0
      · simpa only [actualSmoothSlackFactorS,if_pos hb] using h.2.1
      · simpa only [actualSmoothSlackFactorS,if_neg hb] using h.2.2.2
    unfold D actualSmoothWeightedJet actualSmoothSlackDerivative
    rw [mul_add,←mul_assoc,←mul_assoc]
    refine (abs_add_le ..).trans ?_
    have h1' : |(r.f x*actualSmoothSlackFactorR δ (ε n) (κ n) (r.f x) (t.f x) b)*r.df j x|≤C/δ*|r.df j x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h2' : |(r.f x*actualSmoothSlackFactorS δ (ε n) (κ n) (r.f x) (t.f x) b)*t.df j x|≤C/δ*|t.df j x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    unfold M
    exact (add_le_add h1' h2').trans_eq (by ring)
  have hBd0 : ∀ᵐ x ∂volume,|D0 x|≤M x := by
    filter_upwards [hP] with x hx
    exact le_of_tendsto hx.2.abs (Eventually.of_forall fun n=>hBd n x)
  have hI : Integrable (fun x=>(2*M x)^2) := by
    have hR := (r.dfMem j).norm.add (t.dfMem j).norm
    have h := hR.const_smul (2*(C/δ))
    have hh := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Real.norm_eq_abs,sq_abs,M,mul_assoc] using hh
  have h := tendsto_integral_of_dominated_convergence (fun x=>(2*M x)^2)
    (fun n=>((hDm n).sub hD0).aestronglyMeasurable.pow 2) hI
    (fun n=>by
      filter_upwards [hBd0] with x hx
      change ‖(D n x-D0 x)^2‖≤_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (abs_sub_le (D n x) 0 (D0 x)).trans (by simpa only [sub_zero,zero_sub,abs_neg] using add_le_add (hBd n x) hx)
      have h' : |D n x-D0 x|≤2*M x := by linarith only [h]
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*M x)).mpr h')
    (by filter_upwards [hP] with x hx; simpa only [sub_self,zero_pow (by decide : 2≠0)] using (hx.2.sub (tendsto_const_nhds (x:=D0 x))).pow 2)
  simpa only [integral_zero,D,D0] using h

#print axioms actual_smooth_slack_weighted_jet_data
#print axioms actual_smooth_slack_weighted_removal
end LiebFiniteSpinSewing
