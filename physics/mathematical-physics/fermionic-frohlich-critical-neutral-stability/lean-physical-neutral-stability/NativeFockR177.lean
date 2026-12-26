import NativeFockR176
noncomputable section
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable (μ:Measure X)[μ.IsAddHaarMeasure]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]

def physicalDiffStep (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹

theorem physical_diff_step_pos (n:ℕ):0<physicalDiffStep n:=by unfold physicalDiffStep;positivity

theorem physical_diff_step_le (n:ℕ):physicalDiffStep n≤1:=by
  unfold physicalDiffStep
  rw [inv_le_one₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem physical_diff_step_tendsto:Tendsto physicalDiffStep atTop (𝓝[≠] (0:ℝ)):=by
  have h:Tendsto physicalDiffStep atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall (fun n=>by simpa using (physical_diff_step_pos n).ne')⟩

def physicalTranslateLp (v:X):Lp E 2 μ→ₗᵢ[ℝ]Lp E 2 μ:=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x=>x+v) (measurePreserving_add_right μ v)

def physicalDiffQ (v:X)(n:ℕ)(a:Lp E 2 μ):Lp E 2 μ:=
  (physicalDiffStep n)⁻¹ • (physicalTranslateLp μ (physicalDiffStep n•v) a-a)

theorem physical_diffQ_ae (v:X)(n:ℕ)(a:Lp E 2 μ):
    physicalDiffQ μ v n a=ᵐ[μ](fun x=>(physicalDiffStep n)⁻¹•(a (x+physicalDiffStep n•v)-a x)):=by
  let t:=physicalDiffStep n
  let T:=physicalTranslateLp (E:=E) μ (t•v)
  filter_upwards [Lp.coeFn_smul t⁻¹ (T a-a),Lp.coeFn_sub (T a) a,
    Lp.coeFn_compMeasurePreserving a (measurePreserving_add_right μ (t•v))] with x h1 h2 h3
  change physicalDiffQ μ v n a x=t⁻¹•(T a-a) x at h1
  change (T a-a) x=T a x-a x at h2
  change T a x=a (x+t•v) at h3
  rw [h1,h2,h3]

theorem physical_directional_hasDeriv (F:X→E)(hf:ContDiff ℝ 1 F)(x v:X):
    HasDerivAt (fun t:ℝ=>F (x+t•v)) (fderiv ℝ F x v) 0:=by
  have hline:HasDerivAt (fun t:ℝ=>x+t•v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have H:HasFDerivAt F (fderiv ℝ F x) (x+(0:ℝ)•v):=by
    simpa using (hf.differentiable le_rfl x).hasFDerivAt
  exact H.comp_hasDerivAt 0 hline

theorem physical_directional_DQ_pointwise (F:X→E)(hf:ContDiff ℝ 1 F)(x v:X):
    Tendsto (fun n:ℕ=>(physicalDiffStep n)⁻¹•(F (x+physicalDiffStep n•v)-F x)) atTop
      (𝓝 (fderiv ℝ F x v)):=by
  have H:=(hasDerivAt_iff_tendsto_slope.mp (physical_directional_hasDeriv F hf x v)).comp physical_diff_step_tendsto
  simpa [Function.comp_def,slope_def_module] using H

/-- Genuine compact C¹ core difference quotients converge strongly in the
actual full Haar L² space to the electronic directional derivative. -/
theorem physical_directional_DQ_strong (F:X→E)(hf:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(v:X):
    let D:=fun x=>fderiv ℝ F x v
    let a: Lp E 2 μ:=(hf.continuous.memLp_of_hasCompactSupport hc).toLp F
    let b: Lp E 2 μ:=(((hf.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)).toLp D
    Tendsto (fun n=>physicalDiffQ μ v n a) atTop (𝓝 b):=by
  dsimp only
  let D:=fun x=>fderiv ℝ F x v
  have hDc:Continuous D:=(hf.continuous_fderiv le_rfl).clm_apply continuous_const
  have hDs:HasCompactSupport D:=hc.fderiv_apply ℝ v
  let a: Lp E 2 μ:=(hf.continuous.memLp_of_hasCompactSupport hc).toLp F
  let b: Lp E 2 μ:=(hDc.memLp_of_hasCompactSupport hDs).toLp D
  let Q:=fun (n:ℕ) (x:X)=>(physicalDiffStep n)⁻¹ •(F (x+physicalDiffStep n•v)-F x)
  have hQcont(n:ℕ):Continuous (Q n):=continuous_const.smul ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous)
  obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by norm_num)
  obtain ⟨L,hL⟩:=hDs.isCompact.exists_bound_of_continuousOn hDc.continuousOn
  let C:=max 0 L
  have hDbd(x:X):‖D x‖≤C:=by
    by_cases hx:x∈tsupport D
    · exact (hL x hx).trans (le_max_right _ _)
    · have h0:D x=0:=by by_contra h;exact hx (subset_tsupport _ h)
      rw [h0,norm_zero];exact le_max_left _ _
  have hQbd(n:ℕ)(x:X):‖Q n x‖≤(K:ℝ)*‖v‖:=by
    let t:=physicalDiffStep n
    have ht:=physical_diff_step_pos n
    have H:=hK.norm_sub_le (x+t•v) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at H
    change ‖t⁻¹ • (F (x+t•v)-F x)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    calc
      _≤t⁻¹*((K:ℝ)*(t*‖v‖)):=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr ht.le)
      _=(K:ℝ)*‖v‖:=by field_simp [show t≠0 from ht.ne']
  obtain ⟨R,hR⟩:=(hc.isCompact.union hDs.isCompact).isBounded.subset_closedBall (0:X)
  let S:=closedBall (0:X) (max 0 R+‖v‖+1)
  have hOut(n:ℕ)(x:X)(hx:x∉S):Q n x=0∧D x=0:=by
    have hN:max 0 R+‖v‖+1<‖x‖:=by simpa [S,mem_closedBall,dist_zero_right] using hx
    have hF0(y:X)(hy:R<‖y‖):F y=0:=by
      by_contra H
      have H':=hR (Or.inl (subset_tsupport _ H))
      rw [mem_closedBall,dist_zero_right] at H'
      linarith
    have hD0:D x=0:=by
      by_contra H
      have H':=hR (Or.inr (subset_tsupport _ H))
      rw [mem_closedBall,dist_zero_right] at H'
      linarith [le_max_right (0:ℝ) R,norm_nonneg v]
    have hW:‖physicalDiffStep n•v‖≤‖v‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (physical_diff_step_pos n)]
      exact mul_le_of_le_one_left (norm_nonneg _) (physical_diff_step_le n)
    have H:‖x‖≤‖x+physicalDiffStep n•v‖+‖physicalDiffStep n•v‖:=by
      simpa only [add_sub_cancel_right] using (norm_sub_le (x+physicalDiffStep n•v) (physicalDiffStep n•v))
    refine ⟨?_,hD0⟩
    unfold Q
    rw [hF0 _ (by linarith [le_max_right (0:ℝ) R,norm_nonneg v]),hF0 _ (by linarith [le_max_right (0:ℝ) R,norm_nonneg v]),sub_self,smul_zero]
  let bd:=S.indicator (fun _:X=>((K:ℝ)*‖v‖+C)^2)
  have hbd:Integrable bd μ:=(integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne (by finiteness))
  have hDom(n:ℕ)(x:X):‖‖Q n x-D x‖^2‖≤bd x:=by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx:x∈S
    · rw [show bd x=((K:ℝ)*‖v‖+C)^2 by unfold bd;rw [indicator_of_mem hx]]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hQbd n x) (hDbd x))) 2
    · rw [show bd x=0 by unfold bd;rw [indicator_of_notMem hx],(hOut n x hx).1,(hOut n x hx).2,sub_self,norm_zero]
      norm_num
  have hPt(x:X):Tendsto (fun n=>‖Q n x-D x‖^2) atTop (𝓝 0):=by
    have H0:Tendsto (fun n=>Q n x) atTop (𝓝 (D x)):=physical_directional_DQ_pointwise F hf x v
    have H:=((H0.sub (tendsto_const_nhds (x:=D x))).norm).pow 2
    simpa only [sub_self,norm_zero,zero_pow (by norm_num:2≠0)] using H
  have hLIM:=tendsto_integral_of_dominated_convergence bd (fun n=>((hQcont n).sub hDc).norm.pow 2 |>.aestronglyMeasurable)
    hbd (fun n=>Eventually.of_forall (hDom n)) (Eventually.of_forall hPt)
  have hSq(n:ℕ):‖physicalDiffQ μ v n a-b‖^2=∫x,‖Q n x-D x‖^2 ∂μ:=by
    let w:=physicalDiffQ μ v n a-b
    have hw:(Lp.memLp w).toLp (fun x=>w x)=w:=by apply Lp.ext;exact (Lp.memLp w).coeFn_toLp
    have h:=lp_sq_norm_actual_integral (fun x=>w x) (Lp.memLp w)
    rw [hw] at h
    change ‖w‖^2=_
    rw [h]
    apply integral_congr_ae
    have ha:a=ᵐ[μ] F:=(hf.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp
    have hb:b=ᵐ[μ] D:=(hDc.memLp_of_hasCompactSupport hDs).coeFn_toLp
    have ha':∀ᵐ x ∂μ,a (x+physicalDiffStep n•v)=F (x+physicalDiffStep n•v):=
      (measurePreserving_add_right μ (physicalDiffStep n•v)).quasiMeasurePreserving.ae_eq_comp ha
    filter_upwards [ha,ha',hb,physical_diffQ_ae μ v n a,Lp.coeFn_sub (physicalDiffQ μ v n a) b] with x h1 h2 h3 h4 h5
    change w x=(physicalDiffQ μ v n a) x-b x at h5
    rw [h5,h4,h1,h2,h3]
  have hSqLim:Tendsto (fun n=>‖physicalDiffQ μ v n a-b‖^2) atTop (𝓝 0):=by
    simp_rw [hSq]
    simpa using hLIM
  have hNorm:Tendsto (fun n=>‖physicalDiffQ μ v n a-b‖) atTop (𝓝 0):=by
    have H:=hSqLim.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H
  have hSub:Tendsto (fun n=>physicalDiffQ μ v n a-b) atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr hNorm
  have H:=hSub.add_const b
  simpa only [sub_add_cancel,zero_add] using H

end NeutralFrohlichFock
