import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open scoped Topology Interval
open Set Filter MeasureTheory
namespace HairerFloquet
set_option linter.unusedSectionVars false

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [NormOneClass R]

noncomputable def affinePath (X : R) (t : ℝ) : R := 1+t • X
noncomputable def invPath (X : R) (t : ℝ) : R := Ring.inverse (affinePath X t)

theorem affine_unit {X : R} {t : ℝ} (ht : |t| * ‖X‖<1) : IsUnit (affinePath X t) := by
  have hh : ‖-(t • X)‖<1 := by simpa [norm_smul,Real.norm_eq_abs] using ht
  simpa [affinePath,sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hh

theorem affine_mul_inv {X : R} {t : ℝ} (ht : |t| * ‖X‖<1) :
    affinePath X t*invPath X t=1 := Ring.mul_inverse_cancel _ (affine_unit ht)

theorem inv_mul_affine {X : R} {t : ℝ} (ht : |t| * ‖X‖<1) :
    invPath X t*affinePath X t=1 := Ring.inverse_mul_cancel _ (affine_unit ht)

theorem invPath_tsum {X : R} {t : ℝ} (ht : |t| * ‖X‖<1) :
    invPath X t=∑' n : ℕ, (-(t • X))^n := by
  have hh : ‖-(t • X)‖<1 := by simpa [norm_smul,Real.norm_eq_abs] using ht
  simpa [invPath,affinePath,sub_neg_eq_add] using (geom_series_eq_inverse _ hh).symm

theorem invPath_closeness {X : R} {t r : ℝ} (hr : 0        ≤        r) (hr1 : r<1)
    (ht : |t| * ‖X‖        ≤        r) :
    ‖invPath X t-1‖        ≤        r/(1-r) := by
  let y := -(t • X)
  have hy : ‖y‖        ≤        r := by simpa [y,norm_smul,Real.norm_eq_abs] using ht
  have hy' : ‖y‖<1 := hy.trans_lt hr1
  rw [invPath_tsum (ht.trans_lt hr1)]
  change ‖(∑' n : ℕ, y^n)-1‖       ≤       _
  rw [(summable_geometric_of_norm_lt_one hy').tsum_eq_zero_add, pow_zero,add_sub_cancel_left]
  have hsR : Summable (fun n : ℕ => r^(n+1)) :=
    (summable_geometric_of_lt_one hr hr1).comp_injective Nat.succ_injective
  have hComp (n : ℕ) : ‖y^(n+1)‖       ≤       r^(n+1) :=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)
  have hsy := Summable.of_nonneg_of_le (fun n => norm_nonneg (y^(n+1))) hComp hsR
  refine (norm_tsum_le_tsum_norm hsy).trans ?_
  calc
    ∑' n : ℕ, ‖y^(n+1)‖       ≤       ∑' n : ℕ, r^(n+1) := hsy.tsum_le_tsum hComp hsR
    _ = _ := by simp_rw [pow_succ]; rw [tsum_mul_right,tsum_geometric_of_lt_one hr hr1,div_eq_inv_mul]

theorem affine_commute {X Y : R} (h : Commute X Y) (t : ℝ) :
    Commute (affinePath X t) Y := by
  unfold affinePath
  exact (Commute.one_left _).add_left (h.smul_left t)

theorem affine_inverse_commute {X Y : R} (h : Commute X Y) {t : ℝ} (ht : |t| * ‖X‖<1) :
    Commute (invPath X t) Y := by
  obtain ⟨u,hu⟩ := affine_unit ht
  have hc : Commute (u:R) Y := hu ▸ affine_commute h t
  have hh := hc.units_inv_left
  change Commute (Ring.inverse (affinePath X t)) Y
  rw [←hu,Ring.inverse_unit]
  exact hh

theorem invPath_deriv {X : R} {t : ℝ} (ht : |t| * ‖X‖<1) :
    HasDerivAt (invPath X) (-(invPath X t*X*invPath X t)) t := by
  obtain ⟨u,hu⟩ := affine_unit ht
  have hd : HasDerivAt (affinePath X) X t := by
    change HasDerivAt (fun s : ℝ => (1:R)+s • X) X t
    convert ((hasDerivAt_id t).smul_const X).const_add (1:R) using 1
    simp only [one_smul]
  have hh := (hasFDerivAt_ringInverse (𝕜:=ℝ) u)
  rw [hu] at hh
  have he := hh.comp_hasDerivAt t hd
  have hv : ((u⁻¹ : Rˣ):R)=invPath X t := by
    unfold invPath
    rw [←hu,Ring.inverse_unit]
  simpa [hv,ContinuousLinearMap.mulLeftRight_apply,mul_assoc] using he

noncomputable def capPhase (t : ℝ) : ℝ := max (-1) (min 2 t)
theorem capPhase_continuous : Continuous capPhase := continuous_const.max (continuous_const.min continuous_id)
theorem capPhase_abs (t : ℝ) : |capPhase t|        ≤        2 := by
  unfold capPhase
  rw [abs_le]
  exact ⟨by have h := le_max_left (-1:ℝ) (min 2 t); linarith, max_le (by norm_num) (min_le_left _ _)⟩
theorem capPhase_on_window {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : capPhase t=t := by
  unfold capPhase
  rw [min_eq_right (by linarith [ht.2]),max_eq_right (by linarith [ht.1])]

noncomputable def logIntegrand (X : R) (t : ℝ) : R := X*invPath X (capPhase t)
noncomputable def logPath (X : R) (t : ℝ) : R := ∫ s in 0..t, logIntegrand X s
noncomputable def principalLog (X : R) : R := logPath X 1

theorem capPhase_unit_radius {X : R} (hX : ‖X‖<1/2) (t : ℝ) : |capPhase t| * ‖X‖<1 := by
  exact (mul_le_mul_of_nonneg_right (capPhase_abs t) (norm_nonneg X)).trans_lt (by linarith)

theorem logIntegrand_continuous {X : R} (hX : ‖X‖<1/2) : Continuous (logIntegrand X) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact continuousAt_const.mul (((invPath_deriv (capPhase_unit_radius hX t)).continuousAt).comp
    capPhase_continuous.continuousAt)

theorem logPath_deriv {X : R} (hX : ‖X‖<1/2) (t : ℝ) :
    HasDerivAt (logPath X) (logIntegrand X t) t := by
  have hc := logIntegrand_continuous hX
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem integral_commutes {f : ℝ→R} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (Y : R) (hc : ∀ t, Commute (f t) Y) : Commute (∫ t in a..b, f t) Y := by
  change (∫ t in a..b, f t)*Y = Y*(∫ t in a..b, f t)
  calc
    _ = ∫ t in a..b, f t*Y := by
      simpa using ((ContinuousLinearMap.mulLeftRight ℝ R 1 Y).intervalIntegral_comp_comm hf).symm
    _ = ∫ t in a..b, Y*f t := intervalIntegral.integral_congr fun t _ => hc t
    _ = _ := by
      simpa [mul_assoc] using (ContinuousLinearMap.mulLeftRight ℝ R Y 1).intervalIntegral_comp_comm hf

theorem logPath_commute {X Y : R} (hX : ‖X‖<1/2) (h : Commute X Y) (t : ℝ) :
    Commute (logPath X t) Y :=
  integral_commutes ((logIntegrand_continuous hX).intervalIntegrable _ _) Y
    (fun s => h.mul_left (affine_inverse_commute h (capPhase_unit_radius hX s)))

theorem logPath_pairwise_commute {X : R} (hX : ‖X‖<1/2) (s t : ℝ) :
    Commute (logPath X s) (logPath X t) :=
  logPath_commute hX (logPath_commute hX (Commute.refl X) t).symm s

theorem exp_logPath_deriv {X : R} (hX : ‖X‖<1/2) (t : ℝ) :
    HasDerivAt (fun s => NormedSpace.exp ℝ (logPath X s))
      (NormedSpace.exp ℝ (logPath X t)*logIntegrand X t) t := by
  let L := logPath X
  let E : R→R := NormedSpace.exp ℝ
  have hh := (logPath_deriv hX t).sub_const (L t)
  have h' : HasFDerivAt E (1:R→L[ℝ] R) (L t-L t) := by
    rw [sub_self]
    exact hasFDerivAt_exp_zero
  have hd := (h'.comp_hasDerivAt t hh).const_mul (E (L t))
  apply hd.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  change E (L s) = E (L t)*E (L s-L t)
  rw [←NormedSpace.exp_add_of_commute ((logPath_pairwise_commute hX t s).sub_right (Commute.refl _))]
  congr 1
  abel

theorem exp_logPath_eq_affine {X : R} (hX : ‖X‖<1/2) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    NormedSpace.exp ℝ (logPath X t)=affinePath X t := by
  let E s := NormedSpace.exp ℝ (logPath X s)
  let F s := E s*invPath X s
  have hR (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : |s| * ‖X‖<1 := by
    rw [abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (by linarith)
  have hF (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivAt F 0 s := by
    have hh := (exp_logPath_deriv hX s).mul (invPath_deriv (hR s hs))
    have hc := affine_inverse_commute (Commute.refl X) (hR s hs)
    convert hh using 1
    dsimp [logIntegrand]
    rw [capPhase_on_window hs]
    have hcomm := hc.eq
    change 0=E s*(X*invPath X s)*invPath X s + E s*-(invPath X s*X*invPath X s)
    rw [hcomm]
    noncomm_ring
  have hEq : F t=F 0 := by
    have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hF s hs).differentiableAt) (C:=0)
      (fun s hs => by rw [(hF s hs).deriv,norm_zero])
      (by norm_num : (0:ℝ)∈Icc 0 1) ht
    rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hh
    exact hh
  have hF0 : F 0=1 := by
    simp [F,E,logPath,invPath,affinePath]
  calc
    E t = F t*affinePath X t := by
      change E t=E t*invPath X t*affinePath X t
      rw [mul_assoc,inv_mul_affine (hR t ht),mul_one]
    _ = _ := by rw [hEq,hF0,one_mul]


theorem cap_radius_inv_deviation {X : R} (hx : ‖X‖<1/4) :
    ‖invPath X 1-1‖<1/2 := by
  have hu : ‖invPath X 1-1‖       ≤       ‖X‖/(1-‖X‖) :=
    invPath_closeness (norm_nonneg X) (by linarith) (by simp)
  refine hu.trans_lt ((div_lt_iff₀ (by linarith : 0<1-‖X‖)).mpr ?_)
  linarith

theorem window_unit_radius {X : R} (hX : ‖X‖<1/2) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    |t| * ‖X‖<1 := by rw [←capPhase_on_window ht]; exact capPhase_unit_radius hX t

theorem inverse_integrand_reflect {X : R} (hX : ‖X‖<1/4) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    logIntegrand (invPath X 1-1) t= -logIntegrand X (1-t) := by
  let Y := invPath X 1-1
  let M := affinePath X 1
  have hp : ‖X‖<1/2 := by linarith
  have hY : ‖Y‖<1/2 := cap_radius_inv_deviation hX
  have ht' : 1-t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hM0 := window_unit_radius hp (by norm_num : (1:ℝ)∈Icc 0 1)
  have hyM : Y*M= -X := by
    dsimp [Y,M]
    rw [sub_mul,one_mul,inv_mul_affine hM0]
    simp [affinePath]
  have ha : affinePath Y t*M=affinePath X (1-t) := by
    rw [affinePath,add_mul,smul_mul_assoc,one_mul,hyM]
    simp only [M,affinePath,one_smul,smul_neg,sub_eq_add_neg,add_assoc]
    rw [add_smul,one_smul,neg_smul]
  have hR : invPath Y t=M*invPath X (1-t) := by
    have hh : affinePath Y t*(M*invPath X (1-t))=1 := by
      rw [←mul_assoc,ha,affine_mul_inv (window_unit_radius hp ht')]
    calc
      invPath Y t = invPath Y t*(affinePath Y t*(M*invPath X (1-t))) := by rw [hh,mul_one]
      _ = _ := by rw [←mul_assoc,inv_mul_affine (window_unit_radius hY ht),one_mul]
  change logIntegrand Y t= -logIntegrand X (1-t)
  rw [logIntegrand,logIntegrand,capPhase_on_window ht,capPhase_on_window ht',
    hR,←mul_assoc,hyM,neg_mul]

theorem principalLog_of_inverse {X : R} (hX : ‖X‖<1/4) :
    principalLog (invPath X 1-1)= -principalLog X := by
  unfold principalLog logPath
  rw [←intervalIntegral.integral_neg]
  have hI : (∫ t in (0:ℝ)..1, -logIntegrand X (1-t)) = ∫ t in (0:ℝ)..1, -logIntegrand X t := by
    convert (intervalIntegral.integral_comp_sub_left (f:=fun s => -logIntegrand X s) (a:=0) (b:=1) 1) using 1
    norm_num
  rw [←hI]
  apply intervalIntegral.integral_congr
  intro t ht
  exact inverse_integrand_reflect hX (by simpa [uIcc_of_le zero_le_one] using ht)

theorem invPath_intertwine {X Y : R} (K : R) (h : X*K=K*Y)
    {t : ℝ} (hX : |t| * ‖X‖<1) (hY : |t| * ‖Y‖<1) :
    invPath X t*K=K*invPath Y t := by
  have ha : affinePath X t*K=K*affinePath Y t := by
    unfold affinePath
    rw [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,h]
  calc
    invPath X t*K = invPath X t*(K*(affinePath Y t*invPath Y t)) := by rw [affine_mul_inv hY,mul_one]
    _ = invPath X t*(K*affinePath Y t*invPath Y t) := by noncomm_ring
    _ = invPath X t*(affinePath X t*K*invPath Y t) := by rw [ha]
    _ = _ := by rw [←mul_assoc,←mul_assoc,inv_mul_affine hX,one_mul]

theorem principalLog_intertwine {X Y : R} (hX : ‖X‖<1/2) (hY : ‖Y‖<1/2)
    (K : R) (h : X*K=K*Y) :
    principalLog X*K=K*principalLog Y := by
  unfold principalLog logPath
  have hXint := (logIntegrand_continuous hX).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have hYint := (logIntegrand_continuous hY).intervalIntegrable (μ:=volume) (0:ℝ) 1
  calc
    _ = ∫ t in 0..1, logIntegrand X t*K := by
      simpa using ((ContinuousLinearMap.mulLeftRight ℝ R 1 K).intervalIntegral_comp_comm hXint).symm
    _ = ∫ t in 0..1, K*logIntegrand Y t := by
      apply intervalIntegral.integral_congr
      intro t _
      change (X*invPath X (capPhase t))*K=K*(Y*invPath Y (capPhase t))
      rw [mul_assoc,invPath_intertwine K h (capPhase_unit_radius hX t) (capPhase_unit_radius hY t),
        ←mul_assoc,h,mul_assoc]
    _ = _ := by
      simpa [mul_assoc] using (ContinuousLinearMap.mulLeftRight ℝ R K 1).intervalIntegral_comp_comm hYint

noncomputable def logFactor (X : R) : R := ∫ t in (0:ℝ)..1, invPath X (capPhase t)

theorem principalLog_factor {X : R} (hX : ‖X‖<1/2) : principalLog X=X*logFactor X := by
  have hI : Continuous (fun t => invPath X (capPhase t)) := continuous_iff_continuousAt.mpr
    fun t => (invPath_deriv (capPhase_unit_radius hX t)).continuousAt.comp capPhase_continuous.continuousAt
  unfold principalLog logPath logIntegrand logFactor
  simpa using (ContinuousLinearMap.mulLeftRight ℝ R X 1).intervalIntegral_comp_comm
    (hI.intervalIntegrable (μ:=volume) (0:ℝ) 1)

theorem logFactor_closeness {X : R} (hX : ‖X‖<1/4) : ‖logFactor X-1‖       ≤       2*‖X‖ := by
  have hp : ‖X‖<1/2 := by linarith
  have hI : Continuous (fun t => invPath X (capPhase t)) := continuous_iff_continuousAt.mpr
    fun t => (invPath_deriv (capPhase_unit_radius hp t)).continuousAt.comp capPhase_continuous.continuousAt
  have hEq : logFactor X-1=∫ t in (0:ℝ)..1, invPath X (capPhase t)-1 := by
    rw [intervalIntegral.integral_sub (hI.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const,sub_zero,one_smul]
    rfl
  rw [hEq]
  have hb : ∀ t∈uIoc (0:ℝ) 1, ‖invPath X (capPhase t)-1‖       ≤       2*‖X‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [capPhase_on_window ⟨ht.1.le,ht.2⟩]
    refine (invPath_closeness (norm_nonneg X) (by linarith)
      (by rw [abs_of_nonneg ht.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2)).trans ?_
    apply (div_le_iff₀ (show 0<1-‖X‖ by linarith)).2
    nlinarith only [mul_nonneg (norm_nonneg X) (show 0      ≤      1-2*‖X‖ by linarith)]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb


noncomputable def logFactorSeriesTerm (X : R) (n : ℕ) : R :=
  ((n+1 : ℕ):ℝ)⁻¹ • (-X)^n

theorem logFactor_integral_term (X : R) (n : ℕ) :
    (∫ t in (0:ℝ)..1, (-(t • X))^n) = logFactorSeriesTerm X n := by
  have hD (t : ℝ) : HasDerivAt
      (fun s : ℝ => (((n+1:ℕ):ℝ)⁻¹*s^(n+1)) • (-X)^n) ((-(t • X))^n) t := by
    have hh := ((((hasDerivAt_id t).pow (n+1)).const_mul (((n+1:ℕ):ℝ)⁻¹)).smul_const ((-X)^n))
    convert hh using 1
    have hN : (((n+1:ℕ):ℝ))≠0 := by positivity
    rw [←smul_neg,smul_pow]
    simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,id_eq, mul_one]
    have hp : ((n:ℝ)+1)≠0 := by positivity
    congr 1
    field_simp
  have hI : Continuous (fun t : ℝ => (-(t • X))^n) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hI.intervalIntegrable _ _)]
  simp [logFactorSeriesTerm]

theorem invPath_partial_error {X : R} {t : ℝ} (ht : |t| * ‖X‖<1) (n : ℕ) :
    invPath X t-(∑ j ∈ Finset.range n, (-(t • X))^j) = invPath X t*(-(t • X))^n := by
  let Y := -(t • X)
  have hY : invPath X t-1 = invPath X t*Y := by
    have h := inv_mul_affine ht
    unfold affinePath at h
    rw [mul_add,mul_one] at h
    dsimp [Y]
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub,h,sub_self])
  change invPath X t-(∑ j ∈ Finset.range n, Y^j)=invPath X t*Y^n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,←sub_sub,ih,pow_succ']
    calc
      _ = (invPath X t-1)*Y^n := by noncomm_ring
      _ = _ := by rw [hY,mul_assoc]

theorem logFactor_hasSum {X : R} (hX : ‖X‖<1/4) :
    HasSum (logFactorSeriesTerm X) (logFactor X) := by
  have hp : ‖X‖<1/2 := by linarith
  have hNorm (n : ℕ) : ‖logFactorSeriesTerm X n‖       ≤       ‖X‖^n := by
    have hZ : 1       ≤       (((n+1 : ℕ):ℝ)) := by exact_mod_cast (show 1      ≤      n+1 by omega)
    have hInv := inv_le_one_of_one_le₀ hZ
    unfold logFactorSeriesTerm
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hInv).trans
      (by simpa only [norm_neg] using norm_pow_le (-X) n)
  apply (hasSum_iff_tendsto_nat_of_summable_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm
      (summable_geometric_of_lt_one (norm_nonneg _) (by linarith)))).2
  have hc : Continuous (fun t => invPath X (capPhase t)) := continuous_iff_continuousAt.mpr
    fun t => (invPath_deriv (capPhase_unit_radius hp t)).continuousAt.comp capPhase_continuous.continuousAt
  have hE (n : ℕ) : ‖logFactor X-(∑ j ∈ Finset.range n, logFactorSeriesTerm X j)‖       ≤       2*‖X‖^n := by
    simp_rw [←logFactor_integral_term]
    rw [←intervalIntegral.integral_finset_sum (fun i _ => (show Continuous (fun t : ℝ => (-(t • X))^i) by fun_prop).intervalIntegrable _ _)]
    unfold logFactor
    rw [←intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (Continuous.intervalIntegrable
      (continuous_finset_sum _ (fun i _ => (show Continuous (fun t : ℝ => (-(t • X))^i) by fun_prop))) _ _)]
    have hBound : ∀ t ∈ uIoc (0:ℝ) 1, ‖invPath X (capPhase t)-(∑ j ∈ Finset.range n, (-(t • X))^j)‖       ≤       2*‖X‖^n := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have hti : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
      rw [capPhase_on_window hti,invPath_partial_error (window_unit_radius hp hti)]
      have hn1 : ‖-(t • X)‖       ≤       ‖X‖ := by
        rw [norm_neg,norm_smul,Real.norm_of_nonneg hti.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hti.2
      have hv := invPath_closeness (norm_nonneg X) (by linarith : ‖X‖<1)
        (by simpa [norm_smul,Real.norm_eq_abs] using hn1)
      have hn2 : ‖invPath X t‖      ≤      2 := by
        have hz := norm_add_le (invPath X t-1) (1:R)
        rw [sub_add_cancel,norm_one] at hz
        have hz' : ‖X‖/(1-‖X‖)       ≤       1 := (div_le_iff₀ (by linarith : 0<1-‖X‖)).2 (by linarith)
        linarith
      exact (norm_mul_le _ _).trans
        (mul_le_mul hn2 ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hn1 _))
          (norm_nonneg _) (by norm_num))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hBound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => by simpa [norm_sub_rev] using hE n)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg X) (show ‖X‖<1 by linarith)).const_mul 2

theorem principalLog_actual_series {X : R} (hX : ‖X‖<1/4) :
    principalLog X=X*(∑' n : ℕ, ((n+1 : ℕ):ℝ)⁻¹ • (-X)^n) := by
  rw [principalLog_factor (by linarith : ‖X‖<1/2),←(logFactor_hasSum hX).tsum_eq]
  rfl


section Star
variable [StarRing R] [StarModule ℝ R] [NormedStarGroup R]

theorem star_invPath (X : R) (t : ℝ) : star (invPath X t)=invPath (star X) t := by
  unfold invPath affinePath
  rw [←Ring.inverse_star,star_add,star_one,star_smul,star_trivial]

theorem star_logIntegrand {X : R} (hX : ‖X‖<1/2) (t : ℝ) :
    star (logIntegrand X t)=logIntegrand (star X) t := by
  unfold logIntegrand
  rw [star_mul,star_invPath]
  have hs : ‖star X‖<1/2 := by simpa using hX
  exact (affine_inverse_commute (Commute.refl (star X)) (capPhase_unit_radius hs t)).eq

theorem star_principalLog {X : R} (hX : ‖X‖<1/2) :
    star (principalLog X)=principalLog (star X) := by
  unfold principalLog logPath
  have hC := (logIntegrand_continuous hX).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have hE := (starL' ℝ : R ≃L[ℝ] R).toContinuousLinearMap.intervalIntegral_comp_comm hC
  exact hE.symm.trans (intervalIntegral.integral_congr (fun t _ => star_logIntegrand hX t))

theorem star_unit_inverse (J : Rˣ) (hJ : star (J:R)=-(J:R)) : star ((J⁻¹:Rˣ):R)=-((J⁻¹:Rˣ):R) := by
  let K : R := ((J⁻¹:Rˣ):R)
  have h1 : star K * (-(J:R))=1 := by
    dsimp [K]
    rw [←hJ,←star_mul,Units.mul_inv,star_one]
  calc
    star ((J⁻¹:Rˣ):R) = (star K*(J:R))*K := by dsimp [K]; rw [mul_assoc,Units.mul_inv,mul_one]
    _ = -(star K * (-(J:R)))*K := by simp
    _ = -((J⁻¹:Rˣ):R) := by rw [h1,neg_mul,one_mul]

theorem symplectic_log_hamiltonian {X : R} (hX : ‖X‖<1/4) (K : R)
    (hM : star (affinePath X 1)*K*affinePath X 1=K) :
    star (principalLog X)*K = -(K*principalLog X) := by
  have hp : ‖X‖<1/2 := by linarith
  let Y := invPath X 1-1
  have hY : ‖Y‖<1/2 := cap_radius_inv_deviation hX
  have hMK : star (affinePath X 1)*K=K*invPath X 1 :=
    calc
      _ = (star (affinePath X 1)*K*affinePath X 1)*invPath X 1 := by
        rw [mul_assoc (star (affinePath X 1)*K),affine_mul_inv
          (window_unit_radius hp (by norm_num : (1:ℝ)∈Icc 0 1)),mul_one]
      _ = _ := by rw [hM]
  have hI : star X*K=K*Y := by
    dsimp [Y]
    rw [affinePath,one_smul,star_add,star_one,add_mul,one_mul] at hMK
    rw [mul_sub,mul_one]
    exact (eq_sub_iff_add_eq.mpr (by rw [add_comm,hMK]))
  rw [star_principalLog hp, principalLog_intertwine (by simpa using hp) hY K hI]
  change K*principalLog (invPath X 1-1)=_
  rw [principalLog_of_inverse hX,mul_neg]

theorem conserved_star_bilinear {F : ℝ→R} {A : ℝ→R} (K : R)
    (dF : ∀ t, HasDerivAt F (A t*F t) t)
    (hA : ∀ t, star (A t)*K+K*A t=0) :
    ∀ t, star (F t)*K*F t=star (F 0)*K*F 0 := by
  let C (t : ℝ) := star (F t)*K*F t
  have hDer (t : ℝ) : HasDerivAt C 0 t := by
    have hs := ((starL' ℝ : R ≃L[ℝ] R).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t (dF t)
    have hh := (hs.mul_const K).mul (dF t)
    convert hh using 1
    change 0=star (A t*F t)*K*F t+(star (F t)*K)*(A t*F t)
    rw [star_mul]
    have hZ : star (F t)*(star (A t)*K+K*A t)*F t=0 := by rw [hA,mul_zero,zero_mul]
    rw [←hZ]
    noncomm_ring
  intro t
  have hh := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hDer t).differentiableAt)
    (fun t _ => by rw [(hDer t).deriv,norm_zero]) (C:=0)
    (Set.mem_univ 0) (Set.mem_univ t)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hh
  exact hh

theorem skew_generator_star {J : Rˣ} (hJ : star (J:R)=-(J:R)) {B : R} (hB : star B=B)
    (a : ℝ) :
    star (a • ((J:R)*B))*((J⁻¹:Rˣ):R)+((J⁻¹:Rˣ):R)*(a • ((J:R)*B))=0 := by
  rw [star_smul,star_trivial,star_mul,hJ,hB,smul_mul_assoc,mul_smul_comm,←smul_add]
  simp only [mul_neg,neg_mul,mul_assoc,Units.mul_inv,mul_one]
  rw [←mul_assoc ((J⁻¹:Rˣ):R),Units.inv_mul,one_mul,neg_add_cancel,smul_zero]

end Star


noncomputable def avg (P : ℝ) (B : ℝ→R) : R := P⁻¹ • ∫ t in 0..P, B t
noncomputable def FloquetHessian (α P : ℝ) (J : Rˣ) (M : R) : R :=
  (α*P)⁻¹ • (((J⁻¹:Rˣ):R)*principalLog (M-1))

theorem avg_bound {P C : ℝ} (hP : 0 < P) (B : ℝ→R)
    (hB : ∀ t∈Icc (0:ℝ) P, ‖B t‖      ≤      C) : ‖avg P B‖      ≤      C := by
  have hC := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=P) (f:=B) (fun x hx => hB x (Ioc_subset_Icc_self ((uIoc_of_le hP.le) ▸ hx)))
  rw [sub_zero,abs_of_nonneg hP.le] at hC
  unfold avg
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hP.le)]
  calc
    _       ≤       P⁻¹*(C*P) := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hP.le)
    _ = _ := by field_simp

theorem orbit_fundamental_bound (P α C : ℝ) (hP : 0 < P) (hα : 0 < α) (hC : 0      ≤      C)
    (J : Rˣ) (B U : ℝ→R) (hBc : Continuous B) (hU0 : U 0=1)
    (hB : ∀ t∈Icc (0:ℝ) P, ‖B t‖      ≤      C)
    (hU : ∀ t, HasDerivAt U ((α • ((J:R)*B t))*U t) t) :
    let η := α*‖(J:R)‖*C
    let ρ := η*P*Real.exp (η*P)
    (∀ t∈Icc (0:ℝ) P, ‖U t-1‖      ≤      ρ) ∧
    U P-1=(α*P) • ((J:R)*avg P (fun t => B t*U t)) := by
  intro η ρ
  have hη : 0      ≤      η := by dsimp [η]; positivity
  have hNorm (t : ℝ) (ht : t∈Icc (0:ℝ) P) :
      ‖((α • ((J:R)*B t))*U t)‖      ≤      η*‖U t‖ := by
    rw [smul_mul_assoc,norm_smul,Real.norm_of_nonneg hα.le]
    have h0 := (norm_mul_le ((J:R)*B t) (U t)).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le (J:R) (B t)) (norm_nonneg _))
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg (J:R))) (norm_nonneg (U t))
    dsimp [η]
    nlinarith only [mul_le_mul_of_nonneg_left (h0.trans h1) hα.le]
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun t => (hU t).continuousAt
  have hExp (t : ℝ) (ht : t∈Icc (0:ℝ) P) : ‖U t‖      ≤      Real.exp (η*P) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ:=1) hUc.continuousOn
      (fun _ _ => (hU _).hasDerivWithinAt)
      (by rw [hU0,norm_one]) (fun t hs => (hNorm t ⟨hs.1,hs.2.le⟩).trans_eq (add_zero _).symm) t ht
    rw [gronwallBound_ε0,one_mul,sub_zero] at h
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hη))
  have hFTC (t : ℝ) (ht : t∈Icc (0:ℝ) P) :
      U t-1 = α • ((J:R)*(∫ s in 0..t, B s*U s)) := by
    let S : R→L[ℝ] R := α • (ContinuousLinearMap.mulLeftRight ℝ R (J:R) 1)
    have hD (s : ℝ) : HasDerivAt U (S (B s*U s)) s := by
      simpa [S,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mulLeftRight_apply,mul_assoc]
        using hU s
    have hC' : Continuous (fun s => B s*U s) := hBc.mul hUc
    have hi := hC'.intervalIntegrable (μ:=volume) 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=t) (fun s _ => hD s) (S.continuous.comp hC' |>.intervalIntegrable _ _)
    rw [S.intervalIntegral_comp_comm hi,hU0] at hftc
    simpa [S,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mulLeftRight_apply] using hftc.symm
  constructor
  · intro t ht
    rw [hFTC _ ht,norm_smul,Real.norm_of_nonneg hα.le]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=t) (f:=fun s => B s*U s) (C:=C*Real.exp (η*P)) (fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      have hx : s∈Icc (0:ℝ) P := ⟨hs.1.le,hs.2.trans ht.2⟩
      exact (norm_mul_le _ _).trans (mul_le_mul (hB s hx) (hExp s hx) (norm_nonneg _) hC))
    rw [sub_zero,abs_of_nonneg ht.1] at hi
    have hx := (norm_mul_le (J:R) _).trans
      (mul_le_mul_of_nonneg_left hi (norm_nonneg (J:R)))
    have hxx := mul_le_mul_of_nonneg_left hx hα.le
    have htx := mul_le_mul_of_nonneg_left ht.2
      (show 0      ≤      α*‖(J:R)‖*C*Real.exp (η*P) by positivity)
    dsimp [ρ,η] at *
    nlinarith only [hxx,htx]
  · rw [hFTC P ⟨hP.le,le_rfl⟩,avg,mul_smul_comm,smul_smul]
    have hp : α*P*P⁻¹=α := by rw [mul_assoc,mul_inv_cancel₀ hP.ne',mul_one]
    rw [hp]

theorem FloquetHessian_matches_average {P α C : ℝ} (hP : 0 < P) (hα : 0 < α) (hC : 0      ≤      C)
    (J : Rˣ) (B U : ℝ→R) (hBc : Continuous B) (hU0 : U 0=1)
    (hB : ∀ t∈Icc (0:ℝ) P, ‖B t‖      ≤      C)
    (hU : ∀ t, HasDerivAt U ((α • ((J:R)*B t))*U t) t)
    (hρ : (α*‖(J:R)‖*C)*P*Real.exp ((α*‖(J:R)‖*C)*P)<1/4) :
    ‖FloquetHessian α P J (U P)-avg P B‖       ≤      
      4*C*((α*‖(J:R)‖*C)*P*Real.exp ((α*‖(J:R)‖*C)*P)) := by
  let η := α*‖(J:R)‖*C
  let ρ := η*P*Real.exp (η*P)
  let X := U P-1
  let D := avg P (fun t => B t*U t)
  let B0 := avg P B
  have hρ0 : 0      ≤      ρ := by dsimp [ρ,η]; positivity
  obtain ⟨hUclose,hEq⟩ := orbit_fundamental_bound P α C hP hα hC J B U hBc hU0 hB hU
  have hx : ‖X‖      ≤      ρ := hUclose P ⟨hP.le,le_rfl⟩
  have hx4 : ‖X‖<1/4 := hx.trans_lt hρ
  have hx2 : ‖X‖<1/2 := by linarith
  have hb : FloquetHessian α P J (U P) =D*logFactor X := by
    change (α*P)⁻¹ • (((J⁻¹:Rˣ):R)*principalLog X) = _
    rw [principalLog_factor hx2,←mul_assoc,←smul_mul_assoc]
    have hXeq : X=(α*P) • ((J:R)*D) := hEq
    have hScale : (α*P)⁻¹ • (((J⁻¹:Rˣ):R)*X)=D := by
      rw [hXeq,mul_smul_comm,smul_smul,inv_mul_cancel₀ (by positivity : α*P≠0),one_smul,
         ←mul_assoc (((J⁻¹:Rˣ):R)),Units.inv_mul,one_mul]
    rw [hScale]
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun t => (hU t).continuousAt
  have hd : ‖D-B0‖      ≤      C*ρ := by
    change ‖avg P (fun t => B t*U t)-avg P B‖      ≤      C*ρ
    have hh : avg P (fun t => B t*(U t-1)) = avg P (fun t => B t*U t)-avg P B := by
      unfold avg
      rw [←smul_sub,←intervalIntegral.integral_sub ((hBc.mul hUc).intervalIntegrable _ _)
        (hBc.intervalIntegrable _ _)]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      simp [mul_sub]
    rw [←hh]
    exact avg_bound hP _ fun t ht => (norm_mul_le _ _).trans
      (mul_le_mul (hB t ht) (hUclose t ht) (norm_nonneg _) hC)
  have hD : ‖D‖      ≤      C*ρ+C := by
    have h := norm_add_le (D-B0) B0
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add hd (avg_bound hP B hB))
  have hLf := (logFactor_closeness hx4).trans (show 2*‖X‖      ≤      2*ρ by linarith only [hx])
  rw [hb]
  have hAB : D*logFactor X-B0 = (D-B0)+D*(logFactor X-1) := by noncomm_ring
  rw [hAB]
  have h := (norm_add_le _ _).trans (add_le_add hd
    ((norm_mul_le _ _).trans (mul_le_mul hD hLf
      (norm_nonneg _) (add_nonneg (mul_nonneg hC hρ0) hC))))
  have hρ' : ρ<1/4 := hρ
  exact h.trans (by
    have hh := mul_nonneg (mul_nonneg hC hρ0) (show 0      ≤      1-2*ρ by linarith)
    change C*ρ+(C*ρ+C)*(2*ρ)      ≤      4*C*ρ
    nlinarith only [hh])


theorem near_identity_exp_unit (x : R) : IsUnit (NormedSpace.exp ℝ x) :=
  ⟨⟨NormedSpace.exp ℝ x,NormedSpace.exp ℝ (-x),
      by rw [←NormedSpace.exp_add_of_commute (Commute.refl x).neg_right,add_neg_cancel,NormedSpace.exp_zero],
      by rw [←NormedSpace.exp_add_of_commute (Commute.refl x).neg_left,neg_add_cancel,NormedSpace.exp_zero]⟩,rfl⟩

section StarFloquet
variable [StarRing R] [StarModule ℝ R] [NormedStarGroup R]

theorem FloquetHessian_symmetric (α P : ℝ) (J : Rˣ) (hJ : star (J:R)=-(J:R))
    (M : R) (hm : ‖M-1‖<1/4)
    (hM : star M*((J⁻¹:Rˣ):R)*M=((J⁻¹:Rˣ):R)) :
    star (FloquetHessian α P J M)=FloquetHessian α P J M := by
  have hA : affinePath (M-1) 1=M := by simp [affinePath]
  have hsym := symplectic_log_hamiltonian hm ((J⁻¹:Rˣ):R) (by simpa only [hA] using hM)
  unfold FloquetHessian
  rw [star_smul,star_trivial,star_mul,star_unit_inverse J hJ,mul_neg,hsym,neg_neg]

noncomputable def periodicGauge (P : ℝ) (U : ℝ→R) (L : R) (t : ℝ) : R :=
  U t*NormedSpace.exp ℝ ((-(t/P)) • L)


theorem periodicGauge_transforms {P : ℝ} (U : ℝ→R) (L : R) (t : ℝ)
    (hU : IsUnit (U t)) :
    Ring.inverse (periodicGauge P U L t)*U t = NormedSpace.exp ℝ ((t/P) • L) := by
  have hUnit : IsUnit (periodicGauge P U L t) := hU.mul (near_identity_exp_unit _)
  have hh : periodicGauge P U L t*NormedSpace.exp ℝ ((t/P) • L)=U t := by
    unfold periodicGauge
    rw [mul_assoc,←NormedSpace.exp_add_of_commute
      (((Commute.refl L).smul_left (-(t/P))).smul_right (t/P)),←add_smul,neg_add_cancel,zero_smul,
      NormedSpace.exp_zero,mul_one]
  rw [←hh,←mul_assoc,Ring.inverse_mul_cancel _ hUnit,one_mul]

theorem frozen_constant_preserves_B (α P : ℝ) (hα : 0 < α) (hP : 0 < P)
    (J : Rˣ) (hJ : star (J:R)=-(J:R)) (M : R)
    (hBF : star (FloquetHessian α P J M)=FloquetHessian α P J M) (t : ℝ) :
    star (NormedSpace.exp ℝ ((t/P) • principalLog (M-1)))*
        FloquetHessian α P J M*NormedSpace.exp ℝ ((t/P) • principalLog (M-1)) =
        FloquetHessian α P J M := by
  let L := principalLog (M-1)
  let K := FloquetHessian α P J M
  let Z := P⁻¹ • L
  have hZ : Z=α • ((J:R)*K) := by
    dsimp [Z,K,FloquetHessian,L]
    rw [mul_smul_comm,←mul_assoc,Units.mul_inv,one_mul,smul_smul]
    have he : α*(α*P)⁻¹=P⁻¹ := by field_simp
    rw [he]
  have hA : star Z*K+K*Z=0 := by
    rw [hZ,star_smul,star_trivial,star_mul,hJ,hBF,smul_mul_assoc,mul_smul_comm,←smul_add]
    have hcancel : (K*(-(J:R)))*K+K*((J:R)*K)=0 := by noncomm_ring
    rw [hcancel,smul_zero]
  let E (s : ℝ) := NormedSpace.exp ℝ (s • Z)
  have hd (s : ℝ) : HasDerivAt E (Z*E s) s := by
    have hh := hasDerivAt_exp_smul_const Z s
    have hc : Commute Z (NormedSpace.exp ℝ (s • Z)) := ((Commute.refl Z).smul_right s).exp_right ℝ
    rwa [←hc.eq] at hh
  have hEq := conserved_star_bilinear K hd (fun _ => hA) t
  have hE : E t=NormedSpace.exp ℝ ((t/P) • L) := by simp [E,Z,smul_smul,div_eq_mul_inv]
  have hE0 : E 0=1 := by simp [E]
  rwa [hE,hE0,star_one,one_mul,mul_one] at hEq

theorem periodicGauge_conserves_Hessian {P α : ℝ} (hP : 0 < P) (hα : 0 < α)
    (J : Rˣ) (hJ : star (J:R)=-(J:R)) (U : ℝ→R) (hM : ‖U P-1‖<1/4)
    (hSym : star (U P)*((J⁻¹:Rˣ):R)*U P=((J⁻¹:Rˣ):R))
    {t : ℝ} (hU : IsUnit (U t)) :
    let B_F := FloquetHessian α P J (U P)
    let Q := periodicGauge P U (principalLog (U P-1)) t
    star (Ring.inverse Q*U t)*B_F*(Ring.inverse Q*U t)=B_F := by
  intro B_F Q
  have hbf := FloquetHessian_symmetric α P J hJ (U P) hM hSym
  dsimp only [Q,B_F]
  rw [periodicGauge_transforms _ _ _ hU]
  exact frozen_constant_preserves_B α P hα hP J hJ (U P) hbf t

end StarFloquet

theorem uniformly_bounded_linear_zero (K : ℝ) (_hK : 0  ≤  K) (f df : ℝ→R)
    (hD : ∀ t, HasDerivAt f (df t) t) (hB : ∀ t, ‖df t‖     ≤     K*‖f t‖)
    (h0 : f 0=0) : ∀ t, f t=0 := by
  have hPos (g dg : ℝ→R) (hG : ∀ t, HasDerivAt g (dg t) t)
      (hB : ∀ t, ‖dg t‖     ≤     K*‖g t‖) (h0 : g 0=0) {t : ℝ} (ht : 0    ≤    t) : g t=0 := by
    have hGc := continuous_iff_continuousAt.mpr fun s => (hG s).continuousAt
    have hh := norm_le_gronwallBound_of_norm_deriv_right_le (a:=0) (b:=t) (δ:=0) hGc.continuousOn
      (fun s _ => (hG s).hasDerivWithinAt) (by simp [h0]) (fun s _ => (hB s).trans_eq (add_zero _).symm)
      t ⟨ht,le_rfl⟩
    rwa [gronwallBound_ε0_δ0,norm_le_zero_iff] at hh
  intro t
  by_cases ht : 0    ≤    t
  · exact hPos f df hD hB h0 ht
  · have hD' (s : ℝ) : HasDerivAt (fun s => f (-s)) (-df (-s)) s := by
      simpa using (hD (-s)).scomp s (hasDerivAt_neg s)
    have hh := hPos (fun s => f (-s)) (fun s => -df (-s)) hD'
      (fun s => by simpa only [norm_neg] using hB (-s)) (by simpa using h0) (t:= -t) (by linarith)
    simpa using hh

theorem fundamental_period_translation {α P C : ℝ} (hα : 0     ≤     α) (hC : 0     ≤     C)
    (J : Rˣ) (B U : ℝ→R) (hBper : Function.Periodic B P)
    (hB : ∀ t, ‖B t‖     ≤     C) (hU0 : U 0=1)
    (hU : ∀ t, HasDerivAt U ((α • ((J:R)*B t))*U t) t) :
    ∀ t, U (t+P)=U t*U P := by
  let A (t : ℝ) := α • ((J:R)*B t)
  let f (t : ℝ) := U (t+P)-U t*U P
  have hD (t : ℝ) : HasDerivAt f (A t*f t) t := by
    have hS := (hU (t+P)).scomp t ((hasDerivAt_id t).add_const P)
    have hS' : HasDerivAt (fun s => U (s+P)) (A t*U (t+P)) t := by
      simpa only [hBper t,one_smul,id_eq] using hS
    have hh := hS'.sub ((hU t).mul_const (U P))
    convert hh using 1
    change A t*(U (t+P)-U t*U P) = A t*U (t+P)-A t*U t*U P
    noncomm_ring
  have hB' (t : ℝ) : ‖A t*f t‖     ≤     (α*‖(J:R)‖*C)*‖f t‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    dsimp [A]
    rw [norm_smul,Real.norm_of_nonneg hα,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _))) hα
  have hh := uniformly_bounded_linear_zero (α*‖(J:R)‖*C) (by positivity) f _ hD hB'
    (by simp [f,hU0])
  intro t
  exact sub_eq_zero.mp (hh t)

theorem actual_gauge_periodic {P : ℝ} (hP : 0 < P) (U : ℝ→R) (hX : ‖U P-1‖<1/4)
    (hshift : ∀ t, U (t+P)=U t*U P) :
    Function.Periodic (periodicGauge P U (principalLog (U P-1))) P := by
  let L := principalLog (U P-1)
  have hExp : NormedSpace.exp ℝ L=U P := by
    have hh := exp_logPath_eq_affine (show ‖U P-1‖<1/2 by linarith) 1 (by norm_num)
    simpa [L,principalLog,affinePath,add_comm] using hh
  intro t
  unfold periodicGauge
  change U (t+P)*NormedSpace.exp ℝ ((-( (t+P)/P)) • L) =
    U t*NormedSpace.exp ℝ ((-(t/P)) • L)
  rw [hshift,add_div,div_self hP.ne',neg_add,add_comm (-(t/P)) (-1),add_smul,
    NormedSpace.exp_add_of_commute (((Commute.refl L).smul_left (-1:ℝ)).smul_right (-(t/P))),neg_one_smul,
    ←hExp,mul_assoc (U t),←mul_assoc (NormedSpace.exp ℝ L),
    ←NormedSpace.exp_add_of_commute (Commute.refl L).neg_right,add_neg_cancel,NormedSpace.exp_zero,one_mul]


theorem periodic_unit_all {P : ℝ} (hP : 0 < P) {Q : ℝ→R}
    (hper : Function.Periodic Q P) (hLoc : ∀ t∈Icc (0:ℝ) P, IsUnit (Q t)) :
    ∀ t, IsUnit (Q t) := by
  intro t
  let j : ℤ := ⌊t/P⌋
  have hx1 : (j:ℝ)*P   ≤   t := (le_div_iff₀ hP).mp (Int.floor_le _)
  have hx2 : t<((j:ℝ)+1)*P := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one _)
  have hh : t-(j:ℝ)*P∈Icc 0 P := ⟨by linarith,by linarith [mul_add P (j:ℝ) 1]⟩
  have he := hper.sub_zsmul_eq (x:=t) j
  rw [zsmul_eq_mul] at he
  exact he ▸ hLoc _ hh

theorem gauge_inverse_global {P : ℝ} (hP : 0 < P) (U : ℝ→R) (L : R)
    (hper : Function.Periodic (periodicGauge P U L) P)
    (hU : ∀ t∈Icc (0:ℝ) P, ‖U t-1‖<1) :
    (∀ t, IsUnit (periodicGauge P U L t)) ∧ (∀ t, IsUnit (U t)) := by
  have hQ := periodic_unit_all hP hper (fun t ht => by
    have hU' : IsUnit (U t) := by
      simpa [affinePath,add_comm] using (affine_unit (X:=U t-1) (t:=1) (by simpa using hU t ht))
    exact hU'.mul (near_identity_exp_unit _))
  refine ⟨hQ,?_⟩
  intro t
  have hM : periodicGauge P U L t*NormedSpace.exp ℝ ((t/P) • L)=U t := by
    unfold periodicGauge
    rw [mul_assoc,←NormedSpace.exp_add_of_commute
      (((Commute.refl L).smul_left (-(t/P))).smul_right (t/P)),←add_smul,neg_add_cancel,zero_smul,
      NormedSpace.exp_zero,mul_one]
  rw [←hM]
  exact (hQ t).mul (near_identity_exp_unit _)

section Hilbert
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
local notation "Op" => E→L[ℝ] E

theorem form_coercivity_from_norm {B BF : Op} {μ δ : ℝ}
    (hB : ∀ x : E, μ*‖x‖^2    ≤    ⟪B x,x⟫) (hF : ‖BF-B‖    ≤    δ) :
    ∀ x : E, (μ-δ)*‖x‖^2    ≤    ⟪BF x,x⟫ := by
  intro x
  have hab := (abs_real_inner_le_norm ((BF-B) x) x).trans
    (mul_le_mul_of_nonneg_right
      (((BF-B).le_opNorm x).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))) (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,inner_sub_left] at hab
  have hL := (abs_le.mp hab).1
  nlinarith only [hL,hB x]

noncomputable def frozenEnergy (BF Q : Op) (x : E) : ℝ :=
  (1/2)*⟪BF (Ring.inverse Q x), Ring.inverse Q x⟫

/-- Part III, §4, frozen positive Floquet energy. The actual first-order
fundamental path and the coercivity of the averaged physical Hessian are
inputs. The monodromy, log, periodic change of coordinates and invariance
are conclusions, not assumptions. -/
theorem actual_frozen_positive_Floquet_energy (P ω C μ : ℝ)
    (hP : 0 < P) (hω : 0 < ω) (hC : 0   ≤   C)
    (J : Opˣ) (hJ : star (J:Op)=-(J:Op))
    (B U : ℝ→Op) (hBc : Continuous B) (hBper : Function.Periodic B P)
    (hBself : ∀ t, star (B t)=B t)
    (hB : ∀ t, ‖B t‖    ≤    C) (hU0 : U 0=1)
    (hU : ∀ t, HasDerivAt U ((ω⁻¹ • ((J:Op)*B t))*U t) t)
    (hAvg : ∀ x : E, μ*‖x‖^2    ≤    ⟪avg P B x,x⟫)
    (hSmall : (ω⁻¹*‖(J:Op)‖*C)*P*Real.exp ((ω⁻¹*‖(J:Op)‖*C)*P)<1/4)
    (hGap : 4*C*((ω⁻¹*‖(J:Op)‖*C)*P*Real.exp ((ω⁻¹*‖(J:Op)‖*C)*P))<μ) :
    let ρ := (ω⁻¹*‖(J:Op)‖*C)*P*Real.exp ((ω⁻¹*‖(J:Op)‖*C)*P)
    let X := U P-1
    let L := principalLog X
    let BF := FloquetHessian ω⁻¹ P J (U P)
    let Q := periodicGauge P U L
    L=X*(∑' n : ℕ, ((n+1 : ℕ):ℝ)⁻¹ • (-X)^n) ∧
    NormedSpace.exp ℝ L=U P ∧
    (∀ t, star (U t)*((J⁻¹:Opˣ):Op)*U t=((J⁻¹:Opˣ):Op)) ∧
    star BF=BF ∧ ‖BF-avg P B‖    ≤    4*C*ρ ∧
    (∀ x : E, (μ-4*C*ρ)*‖x‖^2    ≤    ⟪BF x,x⟫) ∧
    Function.Periodic Q P ∧
    (∀ t, IsUnit (Q t)) ∧
    (∀ t (x : E), x≠0 → 0<frozenEnergy BF (Q t) x) ∧
    (∀ t (x : E), frozenEnergy BF (Q t) (U t x)=(1/2)*⟪BF x,x⟫) := by
  intro ρ X L BF Q
  have hα : 0 < ω⁻¹ := inv_pos.mpr hω
  obtain ⟨hUbd,hEq⟩ := orbit_fundamental_bound P ω⁻¹ C hP hα hC J B U hBc hU0
    (fun t _ => hB t) hU
  have hX : ‖X‖<1/4 := (hUbd P ⟨hP.le,le_rfl⟩).trans_lt hSmall
  have hX' : ‖X‖<1/2 := by linarith
  have hM : NormedSpace.exp ℝ L=U P := by
    have hh := exp_logPath_eq_affine hX' 1 (by norm_num)
    simpa [L,principalLog,affinePath,X,add_comm] using hh
  have hSym : ∀ t, star (U t)*((J⁻¹:Opˣ):Op)*U t=((J⁻¹:Opˣ):Op) := fun t =>
    (conserved_star_bilinear ((J⁻¹:Opˣ):Op) hU
       (fun s => skew_generator_star hJ (hBself s) ω⁻¹) t).trans
         (by rw [hU0,star_one,one_mul,mul_one])
  have hBF : star BF=BF := FloquetHessian_symmetric ω⁻¹ P J hJ (U P) hX (hSym P)
  have hbd : ‖BF-avg P B‖   ≤   4*C*ρ := FloquetHessian_matches_average hP hα hC J B U hBc hU0
    (fun t _ => hB t) hU hSmall
  have hPos : ∀ x : E, (μ-4*C*ρ)*‖x‖^2    ≤    ⟪BF x,x⟫ :=
    form_coercivity_from_norm hAvg hbd
  have hQ : Function.Periodic Q P := actual_gauge_periodic hP U hX
    (fundamental_period_translation hα.le hC J B U hBper hB hU0 hU)
  obtain ⟨hQU,hUU⟩ := gauge_inverse_global hP U L hQ (fun t ht =>
    ((hUbd t ht).trans_lt hSmall).trans (by norm_num))
  refine ⟨principalLog_actual_series hX,hM,hSym,hBF,hbd,hPos,hQ,hQU,?_,?_⟩
  · intro t x hx
    let y := Ring.inverse (Q t) x
    have hy : y≠0 := by
      intro h0
      have hh := congrArg (fun f : Op => f x) (Ring.mul_inverse_cancel _ (hQU t))
      change Q t y=x at hh
      rw [h0,map_zero] at hh
      exact hx hh.symm
    have hProof := hPos y
    have hp : 0<(μ-4*C*ρ)*‖y‖^2 := mul_pos (sub_pos.mpr hGap) (by positivity)
    exact mul_pos (by norm_num) (hp.trans_le hProof)
  · intro t x
    have h := periodicGauge_conserves_Hessian hP hα J hJ U hX (hSym P) (hUU t)
    let A : Op := Ring.inverse (Q t)*U t
    have he : star A*BF*A=BF := h
    have hi := congrArg (fun F : Op => ⟪F x,x⟫) he
    change ⟪(star A) (BF (A x)),x⟫=⟪BF x,x⟫ at hi
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at hi
    exact congrArg (fun r : ℝ => (1/2)*r) hi

end Hilbert

section Physical
open scoped RealInnerProductSpace BigOperators
abbrev SideSpace (n : ℕ) := EuclideanSpace ℝ (Fin n × Bool)
abbrev SideOperator (n : ℕ) := SideSpace n →L[ℝ] SideSpace n

noncomputable def weightedSymplecticLinear {n : ℕ} (Ω : Fin n→ℝ) :
    SideSpace n →ₗ[ℝ] SideSpace n where
  toFun x := WithLp.toLp 2 (fun p : Fin n × Bool =>
    if p.2 then -(Ω p.1*x (p.1,false)) else Ω p.1*x (p.1,true))
  map_add' x y := by
    ext ⟨i,b⟩
    cases b <;> simp [mul_add,add_comm]
  map_smul' a x := by
    ext ⟨i,b⟩
    cases b <;> simp [mul_left_comm]

noncomputable def weightedSymplecticOperator {n : ℕ} (Ω : Fin n→ℝ) : SideOperator n :=
  (weightedSymplecticLinear Ω).toContinuousLinearMap

@[simp] theorem weighted_J_lower {n : ℕ} (Ω : Fin n→ℝ) (x : SideSpace n) (i : Fin n) :
    weightedSymplecticOperator Ω x (i,true)=-(Ω i*x (i,false)) := rfl

@[simp] theorem weighted_J_upper {n : ℕ} (Ω : Fin n→ℝ) (x : SideSpace n) (i : Fin n) :
    weightedSymplecticOperator Ω x (i,false)=Ω i*x (i,true) := rfl

theorem weighted_J_inverse_multiplications {n : ℕ} (Ω : Fin n→ℝ)
    (hΩ : ∀ i, 0 < Ω i) :
    weightedSymplecticOperator Ω*(-weightedSymplecticOperator (fun i => (Ω i)⁻¹))=1 ∧
      (-weightedSymplecticOperator (fun i => (Ω i)⁻¹))*weightedSymplecticOperator Ω=1 := by
  constructor <;> ext x ⟨i,b⟩ <;> cases b <;>
    simp [ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.one_apply,
      ←mul_assoc, mul_inv_cancel₀ (hΩ i).ne',inv_mul_cancel₀ (hΩ i).ne']

noncomputable def weightedSymplecticUnit {n : ℕ} (Ω : Fin n→ℝ) (hΩ : ∀ i, 0 < Ω i) : (SideOperator n)ˣ :=
  ⟨weightedSymplecticOperator Ω,-weightedSymplecticOperator (fun i => (Ω i)⁻¹),
    (weighted_J_inverse_multiplications Ω hΩ).1,(weighted_J_inverse_multiplications Ω hΩ).2⟩

theorem weightedSymplectic_skew {n : ℕ} (Ω : Fin n→ℝ) :
    star (weightedSymplecticOperator Ω) = -weightedSymplecticOperator Ω := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right (𝕜:=ℝ)
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.neg_apply,inner_neg_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [←Finset.sum_neg_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [weighted_J_upper,weighted_J_lower]
  ring

theorem weightedSymplectic_norm_bound {n : ℕ} (Ω : Fin n→ℝ) (L : ℝ)
    (hL : 0  ≤  L) (hΩ : ∀ i, |Ω i|  ≤  L) :
    ‖weightedSymplecticOperator Ω‖  ≤  L := by
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro x
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hL (norm_nonneg x))
  rw [←pow_two,←pow_two,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  simp_rw [Real.norm_eq_abs,sq_abs]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_bool,Fintype.sum_bool,weighted_J_upper,weighted_J_lower]
  have h := pow_le_pow_left₀ (abs_nonneg _) (hΩ i) 2
  rw [sq_abs] at h
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (x (i,false))),
    mul_le_mul_of_nonneg_right h (sq_nonneg (x (i,true)))]

/-- The printed 2π angular-period specialization, with the physical
diagonal-weight symplectic block and error controlled by Λ/ω. -/
theorem physical_frozen_Floquet_Hessian {n : ℕ} [NeZero n] (Ω : Fin n→ℝ)
    (hΩ : ∀ i, 0 < Ω i) (Λ ω C μ : ℝ) (hΛ : 0 ≤ Λ) (hω : 0 < ω) (hC : 0 ≤ C)
    (hΛΩ : ∀ i, |Ω i| ≤ Λ) (B U : ℝ→SideOperator n) (hBc : Continuous B)
    (hBper : Function.Periodic B (2*Real.pi)) (hBself : ∀ t, star (B t)=B t)
    (hB : ∀ t, ‖B t‖ ≤ C) (hU0 : U 0=1)
    (hU : ∀ t, HasDerivAt U ((ω⁻¹ • (weightedSymplecticOperator Ω*B t))*U t) t)
    (hAvg : ∀ x : SideSpace n, μ*‖x‖^2 ≤ ⟪avg (2*Real.pi) B x,x⟫)
    (hSmall : (ω⁻¹*Λ*C)*(2*Real.pi)*Real.exp ((ω⁻¹*Λ*C)*(2*Real.pi))<1/4)
    (hGap : 4*C*((ω⁻¹*Λ*C)*(2*Real.pi)*Real.exp ((ω⁻¹*Λ*C)*(2*Real.pi)))<μ) :
    let P := 2*Real.pi
    let ρ := (ω⁻¹*Λ*C)*P*Real.exp ((ω⁻¹*Λ*C)*P)
    let L := principalLog (U P-1)
    let K := -weightedSymplecticOperator (fun i => (Ω i)⁻¹)
    let B_F := (ω/P) • (K*L)
    let Q := fun t => U t*NormedSpace.exp ℝ (-(t/P) • L)
    NormedSpace.exp ℝ L=U P ∧
    (∀ t, star (U t)*K*U t=K) ∧
    star B_F=B_F ∧ ‖B_F-avg P B‖ ≤ 4*C*ρ ∧
    (∀ x : SideSpace n, (μ-4*C*ρ)*‖x‖^2 ≤ ⟪B_F x,x⟫) ∧
    Function.Periodic Q P ∧ (∀ t, IsUnit (Q t)) ∧
    (∀ t (x : SideSpace n), x≠0 → 0<frozenEnergy B_F (Q t) x) ∧
    (∀ t (x : SideSpace n), frozenEnergy B_F (Q t) (U t x)=(1/2)*⟪B_F x,x⟫) := by
  intro P ρ L K B_F Q
  let J := weightedSymplecticUnit Ω hΩ
  have hP : 0 < P := by dsimp [P]; positivity
  have hj : ‖(J:SideOperator n)‖ ≤ Λ := weightedSymplectic_norm_bound Ω Λ hΛ hΛΩ
  have hJ : star (J:SideOperator n)=-(J:SideOperator n) := weightedSymplectic_skew Ω
  let u := (ω⁻¹*‖(J:SideOperator n)‖*C)*P
  let S := (ω⁻¹*Λ*C)*P
  have hu : u ≤ S := by
    dsimp [u,S]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hω.le)) hC) hP.le
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hr : u*Real.exp u ≤ ρ := mul_le_mul hu (Real.exp_le_exp.mpr hu) (Real.exp_pos _).le hS0
  have hm : u*Real.exp u<1/4 := hr.trans_lt hSmall
  have hrr : 4*C*(u*Real.exp u) ≤ 4*C*ρ :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  have hGG : 4*C*(u*Real.exp u)<μ := hrr.trans_lt hGap
  obtain ⟨_,hM,hSym,hBf,hNorm,hForm,hQ,hQU,hPositive,hPres⟩ :=
    actual_frozen_positive_Floquet_energy P ω C μ hP hω hC J hJ B U hBc hBper hBself
      hB hU0 hU hAvg hm hGG
  have hF : FloquetHessian ω⁻¹ P J (U P)=B_F := by
    change (ω⁻¹*P)⁻¹ • (K*L)=(ω/P) • (K*L)
    have hh : (ω⁻¹*P)⁻¹=ω/P := by field_simp
    rw [hh]
  rw [hF] at hBf hNorm hForm hPositive hPres
  refine ⟨hM,hSym,hBf,hNorm.trans hrr,?_,hQ,hQU,hPositive,hPres⟩
  intro x
  exact (by
    have hp := mul_le_mul_of_nonneg_right (sub_le_sub_left hrr μ) (sq_nonneg ‖x‖)
    exact hp.trans (hForm x))

end Physical
end HairerFloquet
