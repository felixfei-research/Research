import GranularNormalizedShell
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GranularLocal

noncomputable def weightedExpDifference (s : ℝ) (f : Vel→ℝ) := ∫ v, Real.exp (s*‖v‖)*|f v|
noncomputable def jetEnergy (n : ℕ) (f : Vel→ℝ) := ∫ v, ‖iteratedFDeriv ℝ n f v‖^2

lemma volume_real_velocity_ball (x : Vel) {r : ℝ} (hr : 0≤r) :
    (volume : Measure Vel).real (closedBall x r) =
      r^3*(volume : Measure Vel).real (closedBall (0:Vel) 1) := by
  rw [Measure.addHaar_real_closedBall' (volume : Measure Vel) x hr,finrank_euclideanSpace,Fintype.card_fin]

lemma integral_closedBall_upper {g : Vel→ℝ} {r B : ℝ} (hr : 0≤r)
    (hg : Continuous g) (hz : ∀ v∉closedBall (0:Vel) r, g v=0) (hB : ∀ v, g v≤B) :
    (∫ v,g v)≤B*(r^3*(volume : Measure Vel).real (closedBall (0:Vel) 1)) := by
  have he : (closedBall (0:Vel) r).indicator g=g := by
    funext v; by_cases hv : v∈closedBall (0:Vel) r
    · simp [hv]
    · simp [hv,hz v hv]
  rw [←he,integral_indicator measurableSet_closedBall,←volume_real_velocity_ball 0 hr]
  have hb : IntegrableOn (fun _ : Vel=>B) (closedBall (0:Vel) r) :=
    integrableOn_const (measure_closedBall_lt_top (μ:=volume)).ne
  have hgi : IntegrableOn g (closedBall (0:Vel) r) :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using integral_mono hgi hb hB

lemma eventually_small_exp_and_jets (f : ℝ→Vel→ℝ) {A lam : ℝ} (hA : 0<A) (hlam : 0<lam)
    (hData : ∀ R≥1,ContDiff ℝ (↑(⊤:ℕ∞)) (f R) ∧
      ∀ x∉closedBall (0:Vel) (A*R), f R x=0)
    (hDecay : ∀ n,∃ C≥0, ∃ p : ℕ,∀ R≥1,∀ x,
      ‖iteratedFDeriv ℝ n (f R) x‖≤C*R^p*Real.exp (-lam*R)) :
    (∀ s≥0, s*A<lam → Tendsto (fun R=>weightedExpDifference s (f R)) atTop (𝓝 0)) ∧
      ∀ n, Tendsto (fun R=>jetEnergy n (f R)) atTop (𝓝 0) := by
  let V := (volume : Measure Vel).real (closedBall (0:Vel) 1)
  have hV : 0≤V := ENNReal.toReal_nonneg
  constructor
  · intro s hs hsA
    obtain ⟨C,hC,p,hp⟩ := hDecay 0
    let K := C*A^3*V
    have ht : Tendsto (fun R : ℝ=>K*(R^(p+3)*Real.exp (-(lam-s*A)*R))) atTop (𝓝 0) := by
      simpa using (power_exp_lam_atTop (sub_pos.mpr hsA) (p+3)).const_mul K
    refine squeeze_zero' (Filter.Eventually.of_forall fun R=>integral_nonneg (fun _=>by positivity)) ?_ ht
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    have hRp : 0≤R := zero_le_one.trans hR
    obtain ⟨hsm,hz⟩ := hData R hR
    unfold weightedExpDifference
    have hm (x : Vel) : Real.exp (s*‖x‖)*|f R x| ≤ C*R^p*Real.exp (-(lam-s*A)*R) := by
      by_cases hx : x∈closedBall (0:Vel) (A*R)
      · rw [mem_closedBall_zero_iff] at hx
        have hf : |f R x|≤C*R^p*Real.exp (-lam*R) := by
          simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hp R hR x
        calc
          _ ≤ Real.exp (s*(A*R))*(C*R^p*Real.exp (-lam*R)) :=
            mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs)) hf (abs_nonneg _)
              (Real.exp_nonneg _)
          _ = (C*R^p)*(Real.exp (s*(A*R))*Real.exp (-lam*R)) := by ring
          _ = _ := by rw [←Real.exp_add,show s*(A*R)+ -lam*R=-(lam-s*A)*R by ring]
      · rw [hz x hx,abs_zero,mul_zero]; positivity
    have hb := integral_closedBall_upper (mul_nonneg hA.le hRp)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).mul hsm.continuous.abs)
      (fun x hx=>by simp [hz x hx]) hm
    exact hb.trans_eq (by dsimp [K,V]; rw [mul_pow,pow_add]; ring)
  · intro n
    obtain ⟨C,hC,p,hp⟩ := hDecay n
    let K := C^2*A^3*V
    have ht : Tendsto (fun R : ℝ=>K*(R^(2*p+3)*Real.exp (-(2*lam)*R))) atTop (𝓝 0) := by
      simpa using (power_exp_lam_atTop (show 0<2*lam by positivity) (2*p+3)).const_mul K
    refine squeeze_zero' (Filter.Eventually.of_forall fun R=>integral_nonneg (fun _=>sq_nonneg _)) ?_ ht
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    have hRp : 0≤R := zero_le_one.trans hR
    obtain ⟨hsm,hz⟩ := hData R hR
    unfold jetEnergy
    have hb := integral_closedBall_upper (mul_nonneg hA.le hRp)
      ((jet_cont hsm n).pow 2)
      (fun x hx=>by rw [jet_zero_outside isClosed_closedBall hz hx,norm_zero]; norm_num)
      (fun x=>pow_le_pow_left₀ (norm_nonneg _) (hp R hR x) 2)
    exact hb.trans_eq (by
      dsimp [K,V]
      rw [show -(2*lam)*R=(-lam*R)+(-lam*R) by ring,Real.exp_add,mul_pow,pow_add,pow_mul]
      ring)
end GranularLocal
