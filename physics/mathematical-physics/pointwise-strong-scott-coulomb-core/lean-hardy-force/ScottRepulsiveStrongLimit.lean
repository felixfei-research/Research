import ScottActualRepulsiveGraph

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem real_l2_inner_physical {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (G T : α→V) (hG : MemLp G 2 ν) (hT : MemLp T 2 ν) :
    ⟪hG.toLp G,hT.toLp T⟫_ℝ = ∫ x, ⟪G x,T x⟫_ℝ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp,hT.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem real_l2_norm_sq_physical {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (G : α→V) (hG : MemLp G 2 ν) :
    ‖hG.toLp G‖^2 = ∫ x, ‖G x‖^2 ∂ν := by
  rw [←real_inner_self_eq_norm_sq,real_l2_inner_physical]
  simp_rw [real_inner_self_eq_norm_sq]

theorem actual_real_l2_convergence {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (G : α→V) (seq : ℕ→α→V) (hG : MemLp G 2 ν) (hSeq : ∀ n, MemLp (seq n) 2 ν)
    (hErr : Tendsto (fun n=>∫ x,‖seq n x-G x‖^2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n=>(hSeq n).toLp (seq n)) atTop (𝓝 (hG.toLp G)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hNorm (n:ℕ) : ‖(hSeq n).toLp (seq n)-hG.toLp G‖^2=∫ x,‖seq n x-G x‖^2 ∂ν := by
    rw [←MemLp.toLp_sub,real_l2_norm_sq_physical]
    rfl
  have ht : Tendsto (fun n=>Real.sqrt (∫ x,‖seq n x-G x‖^2 ∂ν)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt).tendsto.comp hErr
  refine ht.congr ?_
  intro n
  rw [←hNorm, Real.sqrt_sq (norm_nonneg _)]

/-- Strong graph limits preserve the sign of the actual integrated real Hilbert pairing. -/
theorem real_l2_pair_nonneg_of_graph_limit {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (G T : α→V) (seq seqT : ℕ→α→V)
    (hG : MemLp G 2 ν) (hT : MemLp T 2 ν)
    (hSeq : ∀ n, MemLp (seq n) 2 ν) (hSeqT : ∀ n, MemLp (seqT n) 2 ν)
    (hErr : Tendsto (fun n=>∫ x,‖seq n x-G x‖^2 ∂ν) atTop (𝓝 0))
    (hTErr : Tendsto (fun n=>∫ x,‖seqT n x-T x‖^2 ∂ν) atTop (𝓝 0))
    (hPos : ∀ n, 0≤∫ x,⟪seq n x,seqT n x⟫_ℝ ∂ν) :
    0≤∫ x,⟪G x,T x⟫_ℝ ∂ν := by
  have h1 := actual_real_l2_convergence G seq hG hSeq hErr
  have h2 := actual_real_l2_convergence T seqT hT hSeqT hTErr
  have hp := h1.inner h2 (𝕜:=ℝ)
  rw [←real_l2_inner_physical G T hG hT]
  refine ge_of_tendsto hp (Eventually.of_forall ?_)
  intro n
  rw [real_l2_inner_physical]
  exact hPos n

theorem bounded_real_weight_graph_convergence {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (w:α→ℝ) (hw:AEStronglyMeasurable w ν) {C:ℝ} (hC:0≤C) (hb:∀ᵐ x ∂ν, |w x|≤C)
    (G:α→V) (seq:ℕ→α→V) (hG:MemLp G 2 ν) (hSeq:∀ n,MemLp (seq n) 2 ν)
    (hErr:Tendsto (fun n=>∫ x,‖seq n x-G x‖^2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖w x • seq n x-w x • G x‖^2 ∂ν) atTop (𝓝 0) := by
  have hdom (n:ℕ) : (∫ x,‖w x • seq n x-w x • G x‖^2 ∂ν) ≤ C^2*(∫ x,‖seq n x-G x‖^2 ∂ν) := by
    rw [←integral_const_mul]
    have hF := (hSeq n).sub hG
    have hWF := bounded_real_weight_memLp w hw hC hb _ hF
    simp_rw [←smul_sub]
    apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hWF.1).mp hWF)
      (((memLp_two_iff_integrable_sq_norm hF.1).mp hF).const_mul _)
    filter_upwards [hb] with x hx
    rw [norm_smul,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hdom
  simpa using (tendsto_const_nhds (x:=C^2)).mul hErr

variable {ι : Type*} [Fintype ι]
variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [SFinite μ]

theorem actual_smoothed_repulsive_pair_graph (G T : Ω×Space→V) (seq : ℕ→Ω→Space→V)
    (hG:MemLp G 2 (μ.prod volume)) (hT:MemLp T 2 (μ.prod volume))
    (hC:∀ n,∀ᵐ y ∂μ, ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y))
    (hSeq:∀ n,MemLp (fun z : Ω×Space=>seq n z.1 z.2) 2 (μ.prod volume))
    (hSeqT:∀ n,MemLp (fun z : Ω×Space=>realNegLap (seq n z.1) z.2) 2 (μ.prod volume))
    (hErr:Tendsto (fun n=>∫ z : Ω×Space,‖seq n z.1 z.2-G z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ z : Ω×Space,‖realNegLap (seq n z.1) z.2-T z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    {s τ:ℝ} (hs:0≤s) (hτ:0<τ) (c:Ω→ι→Space) (hc:∀ j,Measurable (fun y=>c y j)) :
    0≤∫ z : Ω×Space,⟪productSmoothedRepulsion s τ c z • G z,T z⟫_ℝ ∂μ.prod volume :=by
  let w : Ω×Space→ℝ:=productSmoothedRepulsion s τ c
  have hw : AEStronglyMeasurable w (μ.prod volume) :=
    (productSmoothedRepulsion_measurable s τ c hc).aestronglyMeasurable
  let C:ℝ:=(Fintype.card ι : ℝ)*(s/τ)
  have hCpos:0≤C:=by unfold C;positivity
  have hb:∀ᵐ z : Ω×Space ∂(μ.prod volume), |w z|≤C:=ae_of_all _ (fun z=>by
    obtain ⟨h0,h1⟩:=finiteSmoothedRepulsion_bound hs hτ (c z.1) z.2
    change |finiteSmoothedRepulsion s τ (c z.1) z.2|≤C
    rwa [abs_of_nonneg h0])
  apply real_l2_pair_nonneg_of_graph_limit
    (fun z:Ω×Space=>w z • G z) T
    (fun n z=>w z • seq n z.1 z.2) (fun n z=>realNegLap (seq n z.1) z.2)
    (bounded_real_weight_memLp w hw hCpos hb G hG) hT
    (fun n=>bounded_real_weight_memLp w hw hCpos hb _ (hSeq n)) hSeqT
    (bounded_real_weight_graph_convergence w hw hCpos hb _ _ hG hSeq hErr)
    hTErr
  intro n
  exact product_smooth_finite_repulsive_pair_nonneg μ (seq n) (hC n) hs hτ c hc (hSeq n) (hSeqT n)

end
end ScottFourier
#print axioms ScottFourier.real_l2_pair_nonneg_of_graph_limit
#print axioms ScottFourier.actual_smoothed_repulsive_pair_graph
