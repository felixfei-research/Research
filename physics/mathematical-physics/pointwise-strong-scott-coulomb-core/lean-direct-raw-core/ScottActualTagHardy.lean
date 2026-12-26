import ScottCutoffSmoothCaccioppoli

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def tagHardyWeight (τ:ℝ)(c:Space)(x:Space):ℝ:=1/coulombR τ c x

theorem tagHardyWeight_measurable (τ:ℝ)(c:Space):
    Measurable (tagHardyWeight τ c) :=by
  unfold tagHardyWeight coulombR
  fun_prop

theorem tagHardyWeight_bound {τ:ℝ}(hτ:0<τ)(c x:Space):
    |tagHardyWeight τ c x|≤1/τ :=by
  have hp:=coulombR_pos hτ c x
  have hR:=coulombR_sq τ c x
  have ht:τ≤coulombR τ c x:=by
    by_contra! h
    nlinarith [sq_nonneg ‖x-c‖,mul_pos (sub_pos.mpr h) (show 0<τ+coulombR τ c x by positivity)]
  unfold tagHardyWeight
  rw [abs_of_nonneg (one_div_nonneg.mpr hp.le)]
  exact one_div_le_one_div_of_le hτ ht

theorem tag_smoothed_hardy_graph (G T:Space→V)(seq:ℕ→Space→V)
    (hG:MemLp G 2 volume)(hT:MemLp T 2 volume)
    (hC:∀ n,ContDiff ℝ 2 (seq n) ∧ HasCompactSupport (seq n))
    (hSeq:∀ n,MemLp (seq n) 2 volume)
    (hSeqT:∀ n,MemLp (realNegLap (seq n)) 2 volume)
    (hErr:Tendsto (fun n=>∫ x:Space,‖seq n x-G x‖^2) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ x:Space,‖realNegLap (seq n) x-T x‖^2) atTop (𝓝 0))
    (τ:ℝ)(hτ:0<τ)(c:Space):
    (∫ x:Space,‖tagHardyWeight τ c x • G x‖^2)≤
      4*(∫ x:Space,⟪G x,T x⟫_ℝ) :=by
  let ν:Measure Space:=volume
  let w:=tagHardyWeight τ c
  have hw: AEStronglyMeasurable w ν := (tagHardyWeight_measurable τ c).aestronglyMeasurable
  have hC0:0≤1/τ:=one_div_nonneg.mpr hτ.le
  have hb:∀ᵐ x ∂ν,|w x|≤1/τ:=ae_of_all _ (tagHardyWeight_bound hτ c)
  have hWG:=bounded_real_weight_memLp w hw hC0 hb G hG
  have hWS (n:ℕ):MemLp (fun x=>w x • seq n x) 2 ν:=
    bounded_real_weight_memLp w hw hC0 hb _ (hSeq n)
  have hWE:=bounded_real_weight_graph_convergence w hw hC0 hb G seq hG hSeq hErr
  have hWconv:=actual_real_l2_convergence _ _ hWG hWS hWE
  have hL:=hWconv.norm.pow 2
  simp only [real_l2_norm_sq_physical] at hL
  have hGconv:=actual_real_l2_convergence _ _ hG hSeq hErr
  have hTconv:=actual_real_l2_convergence _ _ hT hSeqT hTErr
  have hR:=hGconv.inner hTconv (𝕜:=ℝ)
  simp only [real_l2_inner_physical] at hR
  apply le_of_tendsto_of_tendsto hL ((tendsto_const_nhds (x:=(4:ℝ))).mul hR)
  apply Eventually.of_forall
  intro n
  exact actual_smooth_hardy_pair (seq n) (hC n).1 (hC n).2 τ hτ c

set_option maxHeartbeats 1000000 in
theorem actual_tag_singular_hardy (G T:Space→V)(seq:ℕ→Space→V)
    (hG:MemLp G 2 volume)(hT:MemLp T 2 volume)
    (hC:∀ n,ContDiff ℝ 2 (seq n) ∧ HasCompactSupport (seq n))
    (hSeq:∀ n,MemLp (seq n) 2 volume)
    (hSeqT:∀ n,MemLp (realNegLap (seq n)) 2 volume)
    (hErr:Tendsto (fun n=>∫ x:Space,‖seq n x-G x‖^2) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ x:Space,‖realNegLap (seq n) x-T x‖^2) atTop (𝓝 0))
    (c:Space):
    MemLp (fun x=>tagHardyWeight 0 c x • G x) 2 volume ∧
    (∫ x:Space,‖tagHardyWeight 0 c x • G x‖^2)≤
      4*(∫ x:Space,⟪G x,T x⟫_ℝ) :=by
  let ν:Measure Space:=volume
  let τ:ℕ→ℝ:=fun n=>(1:ℝ)/(n+1)
  have hτpos (n:ℕ):0<τ n:=by unfold τ;positivity
  have hτ:Tendsto τ atTop (𝓝 0):=by
    unfold τ
    have h:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_mono (f:=fun n:ℕ=>(n:ℝ)) (fun n=>by linarith) tendsto_natCast_atTop_atTop
    simpa [one_div] using tendsto_inv_atTop_zero.comp h
  let F:ℕ→Space→V:=fun n x=>tagHardyWeight (τ n) c x • G x
  let F0:Space→V:=fun x=>tagHardyWeight 0 c x • G x
  have hf (n:ℕ):MemLp (F n) 2 ν:=bounded_real_weight_memLp _
    (tagHardyWeight_measurable (τ n) c).aestronglyMeasurable
    (one_div_nonneg.mpr (hτpos n).le) (ae_of_all _ (tagHardyWeight_bound (hτpos n) c)) _ hG
  have hf0:AEStronglyMeasurable F0 ν:=
    (tagHardyWeight_measurable 0 c).aestronglyMeasurable.smul hG.1
  let C:=4*(∫ x:Space,⟪G x,T x⟫_ℝ ∂ν)
  have hBound (n:ℕ):(∫ x,‖F n x‖^2 ∂ν)≤C:=
    tag_smoothed_hardy_graph G T seq hG hT hC hSeq hSeqT hErr hTErr (τ n) (hτpos n) c
  have hC0:0≤C:=(integral_nonneg (fun x=>sq_nonneg ‖F 0 x‖)).trans (hBound 0)
  have hL (n:ℕ):AEMeasurable (fun x=>ENNReal.ofReal (‖F n x‖^2)) ν:=
    ((hf n).1.norm.pow 2).aemeasurable.ennreal_ofReal
  have hFatou:=lintegral_liminf_le' hL
  have hoff:∀ᵐ x:Space ∂ν,x≠c:=by
    rw [ae_iff]
    simpa using (measure_singleton (μ:=ν) c)
  have hConv:∀ᵐ x ∂ν,Tendsto (fun n=>ENNReal.ofReal (‖F n x‖^2)) atTop
    (𝓝 (ENNReal.ofReal (‖F0 x‖^2))) :=by
    filter_upwards [hoff] with x hx
    have ht:Tendsto (fun n=>tagHardyWeight (τ n) c x) atTop
        (𝓝 (tagHardyWeight 0 c x)):=by
      simpa [tagHardyWeight,smoothedCoulomb] using smoothedCoulomb_tendsto_zero 1 c x hx τ hτ
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht.smul tendsto_const_nhds).norm.pow 2)
  have hEq:(fun x=>liminf (fun n=>ENNReal.ofReal (‖F n x‖^2)) atTop) =ᵐ[ν]
      (fun x=>ENNReal.ofReal (‖F0 x‖^2)) :=by
    filter_upwards [hConv] with x hx
    exact hx.liminf_eq
  rw [lintegral_congr_ae hEq] at hFatou
  have hB (n:ℕ):(∫⁻ x,ENNReal.ofReal (‖F n x‖^2) ∂ν)≤ENNReal.ofReal C:=by
    rw [←ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm (hf n).1).mp (hf n))
      (ae_of_all _ (fun x=>sq_nonneg ‖F n x‖))]
    exact ENNReal.ofReal_le_ofReal (hBound n)
  have hliminf:liminf (fun n=>∫⁻ x,ENNReal.ofReal (‖F n x‖^2) ∂ν) atTop≤ENNReal.ofReal C:=
    liminf_le_of_frequently_le (Eventually.of_forall hB).frequently
  have hFin:=hFatou.trans hliminf
  have hi0:Integrable (fun x=>‖F0 x‖^2) ν:=by
    have h:=integrable_toReal_of_lintegral_ne_top (hf0.norm.pow 2).aemeasurable.ennreal_ofReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFin)
    change Integrable (fun x=>(ENNReal.ofReal (‖F0 x‖^2)).toReal) ν at h
    exact h.congr (ae_of_all _ (fun x=>ENNReal.toReal_ofReal (sq_nonneg ‖F0 x‖)))
  refine ⟨(memLp_two_iff_integrable_sq_norm hf0).mpr hi0,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi0 (ae_of_all _ (fun x=>sq_nonneg ‖F0 x‖))] at hFin
  exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hFin

end
end ScottFourier
#print axioms ScottFourier.actual_tag_singular_hardy
