import TFIMDipoleGaussianBallConvolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.SetToL1
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace SignedTFIM
open MeasureTheory Set Metric
open scoped ENNReal
theorem gauss_real_exp_decay_integrable (q : ℝ) (hq : 0<q) :
    Integrable (fun x : ℝ => Real.exp (-q * ‖x‖)) := by
  let A := fun n : ℕ => {x : ℝ | (n:ℝ)≤‖x‖ ∧ ‖x‖≤(n:ℝ)+1}
  let V := (volume : Measure ℝ) (closedBall 0 1)
  have hV : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have hA (n : ℕ) : volume (A n) ≤ ENNReal.ofReal ((n:ℝ)+1)^3*V := by
    have hs : A n ⊆ closedBall 0 ((n:ℝ)+1) := fun x hx => by simpa using hx.2
    apply (measure_mono hs).trans
    rw [Measure.addHaar_closedBall' volume (0:ℝ) (by positivity),Module.finrank_self,pow_one]
    apply mul_le_mul_right'
    rw [← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have ht : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa using pow_le_pow_right₀ ht (show 1≤3 by decide)
  have hAM (n : ℕ) : MeasurableSet (A n) := (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hcover : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall; intro x
    exact mem_iUnion.mpr ⟨⌊‖x‖⌋₊,Nat.floor_le (norm_nonneg _),(Nat.lt_floor_add_one _).le⟩
  have hq1 : ‖Real.exp (-q)‖<1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    simpa [Real.exp_lt_one_iff] using neg_lt_zero.mpr hq
  have hs : Summable (fun n : ℕ => ((n:ℝ)+1)^3 * Real.exp (-q*(n:ℝ))) := by
    have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 3 hq1)
    have h' := h.mul_right (Real.exp q)
    convert h' using 1
    funext n
    rw [Nat.cast_add,Nat.cast_one,← Real.exp_nat_mul]
    rw [mul_assoc,← Real.exp_add]
    congr 2
    push_cast
    ring
  have hinfty : (∑' n : ℕ, ENNReal.ofReal (((n:ℝ)+1)^3 * Real.exp (-q*(n:ℝ)))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  constructor
  · fun_prop
  · rw [hasFiniteIntegral_iff_enorm]
    calc
      _ = ∫⁻ x in ⋃ n, A n, ‖Real.exp (-q*‖x‖)‖ₑ := by rw [hcover,Measure.restrict_univ]
      _ ≤ ∑' n, ∫⁻ x in A n, ‖Real.exp (-q*‖x‖)‖ₑ := lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (((n:ℝ)+1)^3 * Real.exp (-q*(n:ℝ)))*V := by
        apply ENNReal.tsum_le_tsum
        intro n
        calc
          _ ≤ ∫⁻ _ in A n, ENNReal.ofReal (Real.exp (-q*(n:ℝ))) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem (hAM n)] with x hx
            rw [Real.enorm_of_nonneg (Real.exp_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hx.1]))
          _ = ENNReal.ofReal (Real.exp (-q*(n:ℝ))) * volume (A n) := by simp
          _ ≤ _ := by
            refine (mul_le_mul_left' (hA n) _).trans_eq ?_
            rw [← ENNReal.ofReal_pow (by positivity),← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),mul_comm (Real.exp _)]
      _ = (∑' n : ℕ, ENNReal.ofReal (((n:ℝ)+1)^3 * Real.exp (-q*(n:ℝ)))) * V := ENNReal.tsum_mul_right
      _ < ⊤ := ENNReal.mul_lt_top hinfty (lt_top_iff_ne_top.mpr hV)
#print axioms gauss_real_exp_decay_integrable
end SignedTFIM

namespace SignedTFIM
open MeasureTheory
theorem gauss_real_even_decay_integrable (q : ℝ) (hq : 0<q) (m : ℕ) :
    Integrable (fun x : ℝ => (‖x‖^2)^m * Real.exp (-q*‖x‖^2)) := by
  let C : ℝ := (2/q)^m * m.factorial * Real.exp (q/2)
  apply ((gauss_real_exp_decay_integrable (q/2) (by positivity)).const_mul C).mono'
  · fun_prop
  · apply ae_of_all
    intro x
    let T := q/2 * ‖x‖^2
    have hT : 0≤T := by positivity
    have hm : T^m ≤ (m.factorial:ℝ)*Real.exp T := by
      simpa [mul_comm] using (div_le_iff₀ (show (0:ℝ)<m.factorial by positivity)).mp (Real.pow_div_factorial_le_exp T hT m)
    have heq : ‖x‖^2 = (2/q)*T := by unfold T; field_simp [hq.ne']
    have hh : Real.exp T*Real.exp (-q*‖x‖^2) = Real.exp (-(q/2)*‖x‖^2) := by
      rw [← Real.exp_add]; congr 1; unfold T; ring
    have hle : Real.exp (-(q/2)*‖x‖^2) ≤ Real.exp (q/2)*Real.exp (-(q/2)*‖x‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (div_nonneg hq.le (by norm_num : (0:ℝ)≤2)) (sq_nonneg (‖x‖-1/2))]
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ = (2/q)^m * T^m * Real.exp (-q*‖x‖^2) := by nth_rw 1 [heq]; rw [mul_pow]
      _ ≤ (2/q)^m * ((m.factorial:ℝ)*Real.exp T) * Real.exp (-q*‖x‖^2) := by gcongr
      _ = ((2/q)^m*(m.factorial:ℝ))*Real.exp (-(q/2)*‖x‖^2) := by rw [←hh]; ring
      _ ≤ C*Real.exp (-(q/2)*‖x‖) := by
        unfold C
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hle (show 0 ≤ (2/q)^m*(m.factorial:ℝ) by positivity)
#print axioms gauss_real_even_decay_integrable
end SignedTFIM

namespace SignedTFIM
open MeasureTheory
theorem gauss_real_even_moment_integrable (q : ℝ) (hq : 0<q) (m : ℕ) :
    Integrable (fun s : ℝ => (s^2)^m*Real.exp (-q*s^2)) := by
  simpa only [Real.norm_eq_abs,sq_abs] using gauss_real_even_decay_integrable q hq m
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set
open scoped Topology
theorem gauss_positive_cutoff_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ t in Ioc (((n:ℝ)+1)⁻¹) ((n:ℝ)+1), f t) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), f t)) := by
  let S := fun n : ℕ => Ioc (((n:ℝ)+1)⁻¹) ((n:ℝ)+1)
  have hb : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb
  have hlim (t : ℝ) : Tendsto (fun n => (S n).indicator f t) atTop (𝓝 ((Ioi (0:ℝ)).indicator f t)) := by
    apply tendsto_const_nhds.congr'
    by_cases ht : 0<t
    · filter_upwards [ha.eventually_lt_const ht, hb.eventually (eventually_ge_atTop t)] with n hl hr
      rw [indicator_of_mem (show t∈Ioi (0:ℝ) from ht),indicator_of_mem (show t ∈ S n from ⟨hl,hr⟩)]
    · apply Eventually.of_forall
      intro n
      change (Ioi (0:ℝ)).indicator f t = (S n).indicator f t
      rw [indicator_of_notMem (show t∉Ioi (0:ℝ) from ht),indicator_of_notMem]
      intro h
      exact ht ((show 0<((n:ℝ)+1)⁻¹ by positivity).trans h.1)
  have h := tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    (Eventually.of_forall (fun n => (hf.indicator (measurableSet_Ioc : MeasurableSet (S n))).aestronglyMeasurable))
    (Eventually.of_forall (fun n => ae_of_all _ (fun t => by
      by_cases ht : t ∈ S n
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht,_root_.norm_zero]; exact norm_nonneg _)))
    hf.norm (ae_of_all _ hlim)
  simpa only [S,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi] using h
noncomputable def gaussHalfMoment (q : ℝ) (m : ℕ) :=
  ∫ s in Ioi (0:ℝ), (s^2)^m*Real.exp (-q*s^2)
theorem gaussOddExpTail (q : ℝ) (hq : 0<q) (m : ℕ) :
    Tendsto (fun s : ℝ => s^(2*m+1)*Real.exp (-q*s^2)) atTop (𝓝 0) := by
  have hs2 : Tendsto (fun s : ℝ => s^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hb := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m+1:ℕ):ℝ) q hq).comp hs2
  have hB : Tendsto (fun s : ℝ => (s^2)^(m+1)*Real.exp (-q*s^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast] using hb
  apply squeeze_zero_norm' _ hB
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  rw [← pow_mul]
  exact pow_le_pow_right₀ hs (by omega)
theorem gaussHalfMoment_recurrence (q : ℝ) (hq : 0<q) (m : ℕ) :
    ((2*m+1:ℕ):ℝ)*gaussHalfMoment q m = 2*q*gaussHalfMoment q (m+1) := by
  let D := fun s : ℝ => ((2*m+1:ℕ):ℝ)*((s^2)^m*Real.exp (-q*s^2)) - 2*q*((s^2)^(m+1)*Real.exp (-q*s^2))
  let F := fun s : ℝ => s^(2*m+1)*Real.exp (-q*s^2)
  have hI : Integrable D :=
    ((gauss_real_even_moment_integrable q hq m).const_mul _).sub
      ((gauss_real_even_moment_integrable q hq (m+1)).const_mul _)
  have hD (s : ℝ) : HasDerivAt F (D s) s := by
    have hE : HasDerivAt (fun t : ℝ => Real.exp (-q*t^2)) (-2*q*s*Real.exp (-q*s^2)) s := by
      have h := (((hasDerivAt_id s).pow 2).const_mul (-q)).exp
      convert h using 1
      norm_num
      ring
    have h := ((hasDerivAt_id s).pow (2*m+1)).mul hE
    convert h using 1
    simp only [Pi.pow_apply,id_eq,mul_one,Nat.add_one_sub_one]
    unfold D
    rw [← pow_mul,← pow_mul,show 2*(m+1)=2*m+1+1 by omega,pow_succ]
    ring
  have hcut := gauss_positive_cutoff_limit D hI
  let a := fun n : ℕ => ((n:ℝ)+1)⁻¹
  let b := fun n : ℕ => (n:ℝ)+1
  have he (n : ℕ) : (∫ s in Ioc (a n) (b n), D s) = F (b n)-F (a n) := by
    have hab : a n≤b n := by
      unfold a b
      exact (inv_le_one_of_one_le₀ (show 1 ≤ (n:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
      hI.intervalIntegrable]
  have hb : Tendsto b atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb
  have hF0 : Tendsto (fun n => F (a n)) atTop (𝓝 0) := by
    have hC : Continuous F := by unfold F; fun_prop
    simpa [F] using ((hC.tendsto 0).comp ha)
  have hFb : Tendsto (fun n => F (b n)) atTop (𝓝 0) := (gaussOddExpTail q hq m).comp hb
  have hh : Tendsto (fun n => ∫ s in Ioc (a n) (b n), D s) atTop (𝓝 0) := by
    simpa only [he,sub_zero] using hFb.sub hF0
  have hzero : (∫ s in Ioi (0:ℝ), D s)=0 := tendsto_nhds_unique hcut hh
  unfold D at hzero
  rw [integral_sub ((gauss_real_even_moment_integrable q hq m).const_mul _).integrableOn
    ((gauss_real_even_moment_integrable q hq (m+1)).const_mul _).integrableOn,
    integral_const_mul,integral_const_mul] at hzero
  exact sub_eq_zero.mp hzero
#print axioms gaussHalfMoment_recurrence
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set
open scoped Topology ENNReal
theorem gaussHalfMoment_zero_scale (q : ℝ) (hq : 0<q) :
    gaussHalfMoment q 0 = (Real.sqrt q)⁻¹ * gaussHalfMoment 1 0 := by
  let a := Real.sqrt q
  have ha : 0<a := Real.sqrt_pos.2 hq
  have ha2 : a^2=q := Real.sq_sqrt hq.le
  let f : ℝ → ℝ := (Ioi (0:ℝ)).indicator (fun x => Real.exp (-(x^2)))
  have hf : Measurable f := (by fun_prop : Measurable (fun x : ℝ => Real.exp (-(x^2)))).indicator measurableSet_Ioi
  have hM : Measurable (fun x : ℝ => a • x) := by fun_prop
  have hs (x : ℝ) : f (a • x) = (Ioi (0:ℝ)).indicator (fun t : ℝ => Real.exp (-q*t^2)) x := by
    by_cases hx : 0<x
    · have hax : a • x ∈ Ioi (0:ℝ) := mul_pos ha hx
      unfold f
      rw [indicator_of_mem hax,indicator_of_mem (show x∈Ioi (0:ℝ) from hx)]
      congr 1
      rw [smul_eq_mul,mul_pow,ha2,neg_mul]
    · have hax : a • x ∉ Ioi (0:ℝ) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hx))
      unfold f
      rw [indicator_of_notMem hax,indicator_of_notMem (show x∉Ioi (0:ℝ) from hx)]
  have h : (∫ x : ℝ, f (a • x)) = a⁻¹ * (∫ x : ℝ, f x) := by
    rw [← integral_map hM.aemeasurable hf.aestronglyMeasurable,Measure.map_addHaar_smul volume ha.ne',
      integral_smul_measure,Module.finrank_self,pow_one,ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr ha.le)]
    rfl
  simp_rw [hs] at h
  unfold f at h
  rw [integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioi] at h
  simpa [gaussHalfMoment,one_mul,a,neg_mul] using h
theorem gaussHalfMoment_pos : 0<gaussHalfMoment 1 0 := by
  unfold gaussHalfMoment
  simp only [pow_zero,one_mul,neg_one_mul]
  have hI : Integrable (fun s : ℝ => Real.exp (-(s^2))) := by
    simpa [neg_one_mul] using gauss_real_even_moment_integrable 1 zero_lt_one 0
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun x => Real.exp_nonneg _))
    hI.integrableOn).mpr
  simp [Function.support,Real.exp_ne_zero,Real.volume_Ioi]
theorem gaussHalfHessian_cutoff_limit (r A B : ℝ) (hr : 0<r) :
    Tendsto (fun n : ℕ => (∫ s in Ioc (((n:ℝ)+1)⁻¹) ((n:ℝ)+1),
       4*A*((s^2)^2*Real.exp (-r^2*s^2))-2*B*((s^2)^1*Real.exp (-r^2*s^2))) /
        gaussHalfMoment 1 0) atTop (𝓝 (3*A/r^5 - B/r^3)) := by
  have hq : 0<r^2 := by positivity
  have hG := gaussHalfMoment_pos
  have h0 := gaussHalfMoment_zero_scale (r^2) hq
  rw [Real.sqrt_sq hr.le] at h0
  have h1 := gaussHalfMoment_recurrence (r^2) hq 0
  have h2 := gaussHalfMoment_recurrence (r^2) hq 1
  norm_num at h1 h2
  have hi1 := (gauss_real_even_moment_integrable (r^2) hq 1).const_mul (2*B)
  have hi2 := (gauss_real_even_moment_integrable (r^2) hq 2).const_mul (4*A)
  have h := (gauss_positive_cutoff_limit _ (hi2.sub hi1)).div_const (gaussHalfMoment 1 0)
  convert h using 1
  congr 1
  change 3*A/r^5 - B/r^3 = (∫ s in Ioi (0:ℝ), 4*A*((s^2)^2*Real.exp (-r^2*s^2))-2*B*((s^2)^1*Real.exp (-r^2*s^2))) / gaussHalfMoment 1 0
  rw [integral_sub hi2.integrableOn hi1.integrableOn,integral_const_mul,integral_const_mul]
  change 3*A/r^5 - B/r^3 = (4*A*gaussHalfMoment (r^2) 2 - 2*B*gaussHalfMoment (r^2) 1) / gaussHalfMoment 1 0
  have h1' : gaussHalfMoment (r^2) 1 = gaussHalfMoment 1 0/(2*r^3) := by
    rw [eq_div_iff (show 2*r^3≠0 by positivity)]
    calc
      _ = r*(2*r^2*gaussHalfMoment (r^2) 1) := by ring
      _ = _ := by rw [←h1,h0]; field_simp
  have h2' : gaussHalfMoment (r^2) 2 = 3*gaussHalfMoment 1 0/(4*r^5) := by
    rw [eq_div_iff (show 4*r^5≠0 by positivity)]
    calc
      _ = (2*r^3)*(2*r^2*gaussHalfMoment (r^2) 2) := by ring
      _ = _ := by rw [←h2,h1']; field_simp
  rw [h1',h2']
  field_simp [hr.ne',hG.ne']
  <;> ring
#print axioms gaussHalfHessian_cutoff_limit
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped Topology RealInnerProductSpace
noncomputable def gaussCutoffMixed (n : ℕ) (z u v : GaussianE) : ℝ :=
  (∫ s in Ioc (((n:ℝ)+1)⁻¹) ((n:ℝ)+1), gaussDD s z u v) / gaussHalfMoment 1 0
noncomputable def gaussPhysicalDipole (z u v : GaussianE) : ℝ :=
  3*⟪z,u⟫*⟪z,v⟫/‖z‖^5-⟪u,v⟫/‖z‖^3
theorem gaussCutoffMixed_tendsto (z u v : GaussianE) (hz : z≠0) :
    Tendsto (fun n => gaussCutoffMixed n z u v) atTop (𝓝 (gaussPhysicalDipole z u v)) := by
  have h := gaussHalfHessian_cutoff_limit ‖z‖ (⟪z,u⟫*⟪z,v⟫) ⟪u,v⟫ (norm_pos_iff.mpr hz)
  have hAlg (s : ℝ) :
      gaussDD s z u v =
       4*(⟪z,u⟫*⟪z,v⟫)*((s^2)^2*Real.exp (-‖z‖^2*s^2))-
        2*⟪u,v⟫*((s^2)^1*Real.exp (-‖z‖^2*s^2)) := by
    unfold gaussDD gaussK
    rw [show -(s^2*‖z‖^2) = -‖z‖^2*s^2 by ring]
    ring
  simpa only [gaussCutoffMixed,gaussPhysicalDipole,hAlg,mul_assoc] using h
theorem gaussCutoffMixed_domination (δ R : ℝ) (hδ : 0<δ) (hR : 0≤R)
    (z u v : GaussianE) (hz : δ≤‖z‖) (hzR : ‖z‖≤R) (n : ℕ) :
    ‖gaussCutoffMixed n z u v‖ ≤
      (4*(R*‖u‖)*(R*‖v‖)*gaussHalfMoment (δ^2) 2 +
          2*(‖u‖*‖v‖)*gaussHalfMoment (δ^2) 1)/gaussHalfMoment 1 0 := by
  let a := ((n:ℝ)+1)⁻¹
  let b := (n:ℝ)+1
  let A := 4*(R*‖u‖)*(R*‖v‖)
  let B := 2*(‖u‖*‖v‖)
  let g := fun s => A*((s^2)^2*Real.exp (-δ^2*s^2)) + B*((s^2)^1*Real.exp (-δ^2*s^2))
  have hi1 := (gauss_real_even_moment_integrable (δ^2) (by positivity) 1).const_mul B
  have hi2 := (gauss_real_even_moment_integrable (δ^2) (by positivity) 2).const_mul A
  have hi : Integrable g := hi2.add hi1
  have hgn (s : ℝ) : 0≤g s := by unfold g A B; positivity
  have hdom (s : ℝ) : ‖gaussDD s z u v‖ ≤ g s := by
    have hK : gaussK s z ≤ Real.exp (-δ^2*s^2) := by
      apply Real.exp_le_exp.mpr
      have hqs : δ^2≤‖z‖^2 := by gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr hqs) (sq_nonneg s)]
    have hp (w : GaussianE) : ‖⟪z,w⟫‖≤R*‖w‖ :=
      (by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm z w : ‖⟪z,w⟫‖ ≤ ‖z‖*‖w‖).trans
        (mul_le_mul_of_nonneg_right hzR (norm_nonneg _))
    have huv : ‖⟪u,v⟫‖≤‖u‖*‖v‖ := by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm u v
    unfold gaussDD
    rw [norm_mul,Real.norm_of_nonneg (show 0≤gaussK s z from Real.exp_nonneg _)]
    calc
      _ ≤ (‖4*s^4*⟪z,u⟫*⟪z,v⟫‖+‖2*s^2*⟪u,v⟫‖) * gaussK s z :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_nonneg _)
      _ ≤ (4*s^4*(R*‖u‖)*(R*‖v‖)+2*s^2*(‖u‖*‖v‖))*Real.exp (-δ^2*s^2) := by
        simp only [norm_mul,Real.norm_of_nonneg (show (0:ℝ)≤4 by norm_num),
          Real.norm_of_nonneg (show (0:ℝ)≤2 by norm_num),Real.norm_of_nonneg ((show 0≤s^4 by positivity)),
          Real.norm_of_nonneg (sq_nonneg s)]
        have h4 : 0 ≤ 4*s^4 := mul_nonneg (by norm_num) (show 0≤s^4 by rw [show s^4=(s^2)^2 by ring]; exact sq_nonneg _)
        have h2 : 0 ≤ 2*s^2 := mul_nonneg (by norm_num) (sq_nonneg s)
        have hu : 0≤R*‖u‖ := mul_nonneg hR (norm_nonneg _)
        have hv : 0≤R*‖v‖ := mul_nonneg hR (norm_nonneg _)
        apply mul_le_mul _ hK (Real.exp_nonneg _) (add_nonneg
          (mul_nonneg (mul_nonneg h4 hu) hv)
          (mul_nonneg h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left (hp u) h4) (hp v) (norm_nonneg _) (mul_nonneg h4 hu))
          (mul_le_mul_of_nonneg_left huv h2)
      _ = _ := by unfold g A B; ring
  unfold gaussCutoffMixed
  rw [norm_div,Real.norm_of_nonneg gaussHalfMoment_pos.le]
  apply div_le_div_of_nonneg_right _ gaussHalfMoment_pos.le
  have hb' : Ioc a b ⊆ Ioi (0:ℝ) := fun _ h => (show 0<a by dsimp [a]; positivity).trans h.1
  have hi' : IntegrableOn g (Ioc a b) := hi.integrableOn
  change ‖∫ s in Ioc a b, gaussDD s z u v‖ ≤ _
  calc
    _ ≤ ∫ s in Ioc a b, g s := norm_integral_le_of_norm_le hi' (ae_of_all _ hdom)
    _ ≤ ∫ s in Ioi (0:ℝ), g s := setIntegral_mono_set hi.integrableOn
      (ae_of_all _ hgn) (Filter.Eventually.of_forall hb')
    _ = _ := by
      unfold g
      rw [integral_add hi2.integrableOn hi1.integrableOn,integral_const_mul,integral_const_mul]
      rfl
#print axioms gaussCutoffMixed_tendsto
#print axioms gaussCutoffMixed_domination
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped Topology RealInnerProductSpace
theorem gaussCutoffMixed_stronglyMeasurable (n : ℕ) (u v : GaussianE) :
    StronglyMeasurable (fun z => gaussCutoffMixed n z u v) := by
  have h : Continuous (fun p : GaussianE × ℝ => gaussDD p.2 p.1 u v) := by unfold gaussDD gaussK; fun_prop
  have hh : StronglyMeasurable (fun z : GaussianE => ∫ s in Ioc (((n:ℝ)+1)⁻¹) ((n:ℝ)+1), gaussDD s z u v) :=
    h.stronglyMeasurable.integral_prod_right'
  simpa only [gaussCutoffMixed,div_eq_mul_inv] using hh.mul (stronglyMeasurable_const (b := (gaussHalfMoment 1 0)⁻¹))
theorem gauss_closedBalls_delta (c d : GaussianE) (r : ℝ) (x y : GaussianE)
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall d r) :
    ‖c-d‖-2*r ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ ‖c-d‖+2*r := by
  have hx' : ‖x-c‖≤r := hx
  have hy' : ‖y-d‖≤r := hy
  have ht₁ := norm_add_le ((x-c)+(c-d)) (d-y)
  have ht₂ := norm_add_le (x-c) (c-d)
  have ht₃ := norm_add_le ((c-x)+(x-y)) (y-d)
  have ht₄ := norm_add_le (c-x) (x-y)
  rw [show (x-c)+(c-d)+(d-y)=x-y by abel,norm_sub_rev d y] at ht₁
  rw [show (c-x)+(x-y)+(y-d)=c-d by abel] at ht₃
  rw [norm_sub_rev c x] at ht₄
  exact ⟨by linarith, by linarith⟩
theorem gaussOffDiagonal_ball_tendsto (c d u v : GaussianE) (r : ℝ)
    (hr : 0≤r) (hsep : 2*r < ‖c-d‖) :
    Tendsto (fun n => ∫ p in closedBall c r ×ˢ closedBall d r,
      gaussCutoffMixed n (p.1-p.2) u v ∂(volume.prod volume)) atTop
      (𝓝 (∫ p in closedBall c r ×ˢ closedBall d r,
      gaussPhysicalDipole (p.1-p.2) u v ∂(volume.prod volume))) := by
  let K := closedBall c r ×ˢ closedBall d r
  let μ := ((volume : Measure GaussianE).prod volume).restrict K
  let δ := ‖c-d‖-2*r
  let R := ‖c-d‖+2*r
  let C := (4*(R*‖u‖)*(R*‖v‖)*gaussHalfMoment (δ^2) 2+
      2*(‖u‖*‖v‖)*gaussHalfMoment (δ^2) 1)/gaussHalfMoment 1 0
  have hm : MeasurableSet K := isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  haveI : IsFiniteMeasure μ := ⟨by
    rw [show μ = ((volume : Measure GaussianE).prod volume).restrict K from rfl,Measure.restrict_apply_univ]
    exact ((isCompact_closedBall c r).prod (isCompact_closedBall d r)).measure_lt_top⟩
  have hδ : 0<δ := sub_pos.mpr hsep
  have hR : 0≤R := by unfold R; positivity
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => C)
  · exact .of_forall (fun n =>
      ((gaussCutoffMixed_stronglyMeasurable n u v).comp_measurable
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro n
    apply (ae_restrict_mem hm).mono
    intro p hp
    exact gaussCutoffMixed_domination δ R hδ hR (p.1-p.2) u v
      (gauss_closedBalls_delta c d r p.1 p.2 hp.1 hp.2).1
      (gauss_closedBalls_delta c d r p.1 p.2 hp.1 hp.2).2 n
  · exact integrable_const _
  · apply (ae_restrict_mem hm).mono
    intro p hp
    exact gaussCutoffMixed_tendsto (p.1-p.2) u v
      (norm_pos_iff.mp (hδ.trans_le (gauss_closedBalls_delta c d r p.1 p.2 hp.1 hp.2).1))
#print axioms gaussOffDiagonal_ball_tendsto
end SignedTFIM

