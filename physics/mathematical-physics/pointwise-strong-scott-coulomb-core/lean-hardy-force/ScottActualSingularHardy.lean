import ScottActualHardyGraph

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [SFinite μ]

theorem hardy_weight_off_diagonal_ae (c:Ω→Space)(hc:Measurable c):
    ∀ᵐ z : Ω×Space ∂μ.prod volume,z.2≠c z.1 :=by
  have hm:MeasurableSet {z:Ω×Space|z.2≠c z.1}:=(measurableSet_eq_fun measurable_snd (hc.comp measurable_fst)).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  apply ae_of_all
  intro y
  rw [ae_iff]
  simpa using (measure_singleton (μ:=(volume:Measure Space)) (c y))

set_option maxHeartbeats 1000000 in
theorem actual_singular_hardy_graph (G T:Ω×Space→V)(seq:ℕ→Ω→Space→V)
    (hG:MemLp G 2 (μ.prod volume))(hT:MemLp T 2 (μ.prod volume))
    (hC:∀ n,∀ᵐ y ∂μ,ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y))
    (hSeq:∀ n,MemLp (fun z:Ω×Space=>seq n z.1 z.2) 2 (μ.prod volume))
    (hSeqT:∀ n,MemLp (fun z:Ω×Space=>realNegLap (seq n z.1) z.2) 2 (μ.prod volume))
    (hErr:Tendsto (fun n=>∫ z:Ω×Space,‖seq n z.1 z.2-G z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ z:Ω×Space,‖realNegLap (seq n z.1) z.2-T z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (c:Ω→Space)(hc:Measurable c):
    MemLp (fun z=>actualHardyWeight 0 c z • G z) 2 (μ.prod volume) ∧
    (∫ z:Ω×Space,‖actualHardyWeight 0 c z • G z‖^2 ∂μ.prod volume)≤
      4*(∫ z:Ω×Space,⟪G z,T z⟫_ℝ ∂μ.prod volume) :=by
  let ν:Measure (Ω×Space):=μ.prod volume
  let τ:ℕ→ℝ:=fun n=>(1:ℝ)/(n+1)
  have hτpos (n:ℕ):0<τ n:=by unfold τ;positivity
  have hτ:Tendsto τ atTop (𝓝 0):=by
    unfold τ
    have h:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_mono (f:=fun n:ℕ=>(n:ℝ)) (fun n=>by linarith) tendsto_natCast_atTop_atTop
    simpa [one_div] using tendsto_inv_atTop_zero.comp h
  let F:ℕ→Ω×Space→V:=fun n z=>actualHardyWeight (τ n) c z • G z
  let F0:Ω×Space→V:=fun z=>actualHardyWeight 0 c z • G z
  have hf (n:ℕ):MemLp (F n) 2 ν:=bounded_real_weight_memLp _
    (actualHardyWeight_measurable (τ n) c hc).aestronglyMeasurable
    (one_div_nonneg.mpr (hτpos n).le) (ae_of_all _ (actualHardyWeight_bound (hτpos n) c)) _ hG
  have hf0:AEStronglyMeasurable F0 ν:=
    (actualHardyWeight_measurable 0 c hc).aestronglyMeasurable.smul hG.1
  let C:=4*(∫ z:Ω×Space,⟪G z,T z⟫_ℝ ∂ν)
  have hBound (n:ℕ):(∫ z,‖F n z‖^2 ∂ν)≤C:=
    actual_smoothed_hardy_graph μ G T seq hG hT hC hSeq hSeqT hErr hTErr
      (τ n) (hτpos n) c hc
  have hC0:0≤C:=(integral_nonneg (fun z=>sq_nonneg ‖F 0 z‖)).trans (hBound 0)
  have hL (n:ℕ): AEMeasurable (fun z=>ENNReal.ofReal (‖F n z‖^2)) ν:=
    ((hf n).1.norm.pow 2).aemeasurable.ennreal_ofReal
  have hFatou:=lintegral_liminf_le' hL
  have hConv:∀ᵐ z ∂ν,Tendsto (fun n=>ENNReal.ofReal (‖F n z‖^2)) atTop
    (𝓝 (ENNReal.ofReal (‖F0 z‖^2))) :=by
    filter_upwards [hardy_weight_off_diagonal_ae μ c hc] with z hz
    have ht : Tendsto (fun n=>actualHardyWeight (τ n) c z) atTop
        (𝓝 (actualHardyWeight 0 c z)) :=smoothedCoulomb_tendsto_zero 1 (c z.1) z.2 hz τ hτ
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht.smul tendsto_const_nhds).norm.pow 2)
  have hEq : (fun z=>liminf (fun n=>ENNReal.ofReal (‖F n z‖^2)) atTop) =ᵐ[ν]
      (fun z=>ENNReal.ofReal (‖F0 z‖^2)) :=by
    filter_upwards [hConv] with z hz
    exact hz.liminf_eq
  rw [lintegral_congr_ae hEq] at hFatou
  have hB (n:ℕ):(∫⁻ z,ENNReal.ofReal (‖F n z‖^2) ∂ν)≤ENNReal.ofReal C:=by
    rw [←ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm (hf n).1).mp (hf n))
      (ae_of_all _ (fun z=>sq_nonneg ‖F n z‖))]
    exact ENNReal.ofReal_le_ofReal (hBound n)
  have hliminf:liminf (fun n=>∫⁻ z,ENNReal.ofReal (‖F n z‖^2) ∂ν) atTop≤ENNReal.ofReal C:=
    liminf_le_of_frequently_le (Eventually.of_forall hB).frequently
  have hFin := hFatou.trans hliminf
  have hi0:Integrable (fun z=>‖F0 z‖^2) ν:=by
    have h := integrable_toReal_of_lintegral_ne_top (hf0.norm.pow 2).aemeasurable.ennreal_ofReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFin)
    change Integrable (fun z=> (ENNReal.ofReal (‖F0 z‖^2)).toReal) ν at h
    exact h.congr (ae_of_all _ (fun z=>ENNReal.toReal_ofReal (sq_nonneg ‖F0 z‖)))
  refine ⟨(memLp_two_iff_integrable_sq_norm hf0).mpr hi0,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi0 (ae_of_all _ (fun z=>sq_nonneg ‖F0 z‖))] at hFin
  exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hFin


variable {ι:Type*} [Fintype ι]

theorem actual_finite_repulsion_memLp (G T:Ω×Space→V)(seq:ℕ→Ω→Space→V)
    (hG:MemLp G 2 (μ.prod volume))(hT:MemLp T 2 (μ.prod volume))
    (hC:∀ n,∀ᵐ y ∂μ,ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y))
    (hSeq:∀ n,MemLp (fun z:Ω×Space=>seq n z.1 z.2) 2 (μ.prod volume))
    (hSeqT:∀ n,MemLp (fun z:Ω×Space=>realNegLap (seq n z.1) z.2) 2 (μ.prod volume))
    (hErr:Tendsto (fun n=>∫ z:Ω×Space,‖seq n z.1 z.2-G z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ z:Ω×Space,‖realNegLap (seq n z.1) z.2-T z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (s:ℝ)(c:Ω→ι→Space)(hc:∀ j,Measurable (fun y=>c y j)):
    MemLp (fun z=>productSmoothedRepulsion s 0 c z • G z) 2 (μ.prod volume) :=by
  classical
  have hj (j:ι):MemLp (fun z=>actualHardyWeight 0 (fun y=>c y j) z • G z) 2 (μ.prod volume):=
    (actual_singular_hardy_graph μ G T seq hG hT hC hSeq hSeqT hErr hTErr _ (hc j)).1
  have hs (j:ι):MemLp (fun z=>smoothedCoulomb s 0 (c z.1 j) z.2 • G z) 2 (μ.prod volume):=by
    convert (hj j).const_smul s using 1
    funext z
    simp only [Pi.smul_apply,smul_smul,actualHardyWeight,smoothedCoulomb,mul_one_div]
  unfold productSmoothedRepulsion finiteSmoothedRepulsion
  simp only [Finset.sum_smul]
  exact memLp_finset_sum _ (fun j _=>hs j)

end
end ScottFourier
#print axioms ScottFourier.actual_singular_hardy_graph

#print axioms ScottFourier.actual_finite_repulsion_memLp
