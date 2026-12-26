import ScottRepulsiveStrongLimit

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι : Type*} [Fintype ι]
variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [SFinite μ]

theorem coulombR_zero_pos (c x:Space) (hne:x≠c) : 0<coulombR 0 c x := by
  unfold coulombR
  simp only [zero_pow (by norm_num : 2≠0),zero_add]
  exact Real.sqrt_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

theorem coulombR_zero_le (τ:ℝ) (c x:Space) : coulombR 0 c x ≤ coulombR τ c x := by
  unfold coulombR
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg τ]

theorem finiteRepulsion_smoothed_bounded {s τ:ℝ} (hs:0≤s) (hτ:0<τ)
    (c:ι→Space) (x:Space) (hneq:∀ j,x≠c j) :
    0≤finiteSmoothedRepulsion s τ c x ∧ finiteSmoothedRepulsion s τ c x ≤ finiteSmoothedRepulsion s 0 c x := by
  refine ⟨(finiteSmoothedRepulsion_bound hs hτ c x).1,?_⟩
  unfold finiteSmoothedRepulsion smoothedCoulomb
  exact Finset.sum_le_sum (fun j _ => div_le_div_of_nonneg_left hs (coulombR_zero_pos _ _ (hneq j))
    (coulombR_zero_le τ _ _))

theorem smoothedCoulomb_tendsto_zero (s:ℝ) (c x:Space) (hneq:x≠c)
    (τ:ℕ→ℝ) (hτ:Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n=>smoothedCoulomb s (τ n) c x) atTop (𝓝 (smoothedCoulomb s 0 c x)) := by
  have hr:Continuous (fun t:ℝ=>coulombR t c x) := by unfold coulombR;fun_prop
  have hp:ContinuousAt (fun t:ℝ=>smoothedCoulomb s t c x) 0 := by
    unfold smoothedCoulomb
    exact continuousAt_const.div hr.continuousAt (coulombR_zero_pos c x hneq).ne'
  exact hp.tendsto.comp hτ

theorem finiteSmoothedRepulsion_tendsto_zero (s:ℝ) (c:ι→Space) (x:Space)
    (hneq:∀ j,x≠c j) (τ:ℕ→ℝ) (hτ:Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n=>finiteSmoothedRepulsion s (τ n) c x) atTop (𝓝 (finiteSmoothedRepulsion s 0 c x)) := by
  classical
  unfold finiteSmoothedRepulsion
  have h (J:Finset ι) : Tendsto (fun n=>∑ j ∈ J,smoothedCoulomb s (τ n) (c j) x) atTop
      (𝓝 (∑ j ∈ J,smoothedCoulomb s 0 (c j) x)) := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J hj hJ =>
      simp only [Finset.sum_insert hj]
      exact (smoothedCoulomb_tendsto_zero s (c j) x (hneq j) τ hτ).add hJ
  exact h Finset.univ

theorem actual_centers_off_diagonal_ae (c:Ω→ι→Space) (hc:∀ j,Measurable (fun y=>c y j)) :
    ∀ᵐ z : Ω×Space ∂μ.prod volume, ∀ j,z.2≠c z.1 j := by
  rw [Filter.eventually_all]
  intro j
  have hm : Measurable (fun z : Ω×Space=>c z.1 j) := (hc j).comp measurable_fst
  have hm2:MeasurableSet {z : Ω×Space|z.2≠c z.1 j}:=(measurableSet_eq_fun measurable_snd hm).compl
  rw [Measure.ae_prod_iff_ae_ae hm2]
  apply ae_of_all
  intro y
  rw [ae_iff]
  simpa using (measure_singleton (μ:=(volume:Measure Space)) (c y j))

/-- The fixed finite-system W G∈L² hypothesis gives actual dominated
convergence of smooth repulsive multiplication, with no N-dependent
constant entering the sign of the limiting pairing. -/
theorem actual_repulsion_product_strong_limit (G:Ω×Space→V) (hG:MemLp G 2 (μ.prod volume))
    {s:ℝ} (hs:0≤s) (c:Ω→ι→Space) (hc:∀ j,Measurable (fun y=>c y j))
    (τ:ℕ→ℝ) (hτpos:∀ n,0<τ n) (hτ:Tendsto τ atTop (𝓝 0))
    (hWG:MemLp (fun z=>productSmoothedRepulsion s 0 c z • G z) 2 (μ.prod volume)) :
    Tendsto (fun n=>∫ z:Ω×Space,‖productSmoothedRepulsion s (τ n) c z • G z-
      productSmoothedRepulsion s 0 c z • G z‖^2 ∂μ.prod volume) atTop (𝓝 0) := by
  let w:=productSmoothedRepulsion s 0 c
  let wn:=fun n=>productSmoothedRepulsion s (τ n) c
  have hmeas (n:ℕ) : AEStronglyMeasurable (wn n) (μ.prod volume) :=
    (productSmoothedRepulsion_measurable s (τ n) c hc).aestronglyMeasurable
  have hmeas0 : AEStronglyMeasurable w (μ.prod volume) :=
    (productSmoothedRepulsion_measurable s 0 c hc).aestronglyMeasurable
  have ha := actual_centers_off_diagonal_ae μ c hc
  have hlim := tendsto_integral_of_dominated_convergence
    (μ:=μ.prod volume) (F:=fun n z=>‖wn n z • G z-w z • G z‖^2) (f:=fun _ : Ω×Space=>(0:ℝ)) (fun z=>‖w z • G z‖^2)
    (fun n=>(((hmeas n).smul hG.1).sub (hmeas0.smul hG.1)).norm.pow 2)
    ((memLp_two_iff_integrable_sq_norm hWG.1).mp hWG)
    (by
      intro n
      filter_upwards [ha] with z hz
      obtain ⟨h0,h1⟩:=finiteRepulsion_smoothed_bounded hs (hτpos n) (c z.1) z.2 hz
      change 0≤wn n z at h0
      change wn n z≤w z at h1
      have hb : 0≤w z := le_trans h0 h1
      have hh : wn n z-w z≤0 := sub_nonpos.mpr h1
      have hh2 : |wn n z-w z|≤|w z| := by
        rw [abs_of_nonpos hh,abs_of_nonneg hb]
        linarith
      rw [Real.norm_of_nonneg (sq_nonneg _),←sub_smul,norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hh2 (norm_nonneg _)) 2)
    (by
      filter_upwards [ha] with z hz
      have hh : Tendsto (fun n=>wn n z) atTop (𝓝 (w z)) :=
        finiteSmoothedRepulsion_tendsto_zero s (c z.1) z.2 hz τ hτ
      have hsmul : Tendsto (fun n=>wn n z • G z) atTop (𝓝 (w z • G z)) := hh.smul tendsto_const_nhds
      have h2 := hsmul.sub (tendsto_const_nhds (x:=w z • G z))
      simpa using h2.norm.pow 2)
  simpa using hlim

theorem actual_singular_repulsive_pair_graph (G T : Ω×Space→V) (seq : ℕ→Ω→Space→V)
    (hG:MemLp G 2 (μ.prod volume)) (hT:MemLp T 2 (μ.prod volume))
    (hC:∀ n,∀ᵐ y ∂μ, ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y))
    (hSeq:∀ n,MemLp (fun z : Ω×Space=>seq n z.1 z.2) 2 (μ.prod volume))
    (hSeqT:∀ n,MemLp (fun z : Ω×Space=>realNegLap (seq n z.1) z.2) 2 (μ.prod volume))
    (hErr:Tendsto (fun n=>∫ z : Ω×Space,‖seq n z.1 z.2-G z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ z : Ω×Space,‖realNegLap (seq n z.1) z.2-T z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    {s:ℝ} (hs:0≤s) (c:Ω→ι→Space) (hc:∀ j,Measurable (fun y=>c y j))
    (hWG:MemLp (fun z=>productSmoothedRepulsion s 0 c z • G z) 2 (μ.prod volume)) :
    0≤∫ z : Ω×Space,⟪productSmoothedRepulsion s 0 c z • G z,T z⟫_ℝ ∂μ.prod volume := by
  let τ:ℕ→ℝ:=fun n=>(1:ℝ)/(n+1)
  have hτpos (n:ℕ):0<τ n:=by unfold τ;positivity
  have hτ:Tendsto τ atTop (𝓝 0):=by
    unfold τ
    have h:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_mono (f:=fun n:ℕ=>(n:ℝ)) (fun n=>by linarith) tendsto_natCast_atTop_atTop
    simpa [one_div] using tendsto_inv_atTop_zero.comp h
  let wn:=fun n=>productSmoothedRepulsion s (τ n) c
  have hL (n:ℕ):MemLp (fun z=>wn n z • G z) 2 (μ.prod volume):=by
    have hw:AEStronglyMeasurable (wn n) (μ.prod volume):=(productSmoothedRepulsion_measurable s (τ n) c hc).aestronglyMeasurable
    have hC:0≤(Fintype.card ι:ℝ)*(s/τ n):=by positivity
    apply bounded_real_weight_memLp _ hw hC _ G hG
    apply ae_of_all
    intro z
    obtain ⟨h0,h1⟩:=finiteSmoothedRepulsion_bound hs (hτpos n) (c z.1) z.2
    change |finiteSmoothedRepulsion s (τ n) (c z.1) z.2|≤_
    rwa [abs_of_nonneg h0]
  apply real_l2_pair_nonneg_of_graph_limit
    (fun z=>productSmoothedRepulsion s 0 c z • G z) T
    (fun n z=>wn n z • G z) (fun _=>T)
    hWG hT hL (fun _=>hT)
    (actual_repulsion_product_strong_limit μ G hG hs c hc τ hτpos hτ hWG)
    (by simp)
  intro n
  exact actual_smoothed_repulsive_pair_graph μ G T seq hG hT hC hSeq hSeqT hErr hTErr hs (hτpos n) c hc

end
end ScottFourier
#print axioms ScottFourier.actual_centers_off_diagonal_ae
#print axioms ScottFourier.actual_repulsion_product_strong_limit
#print axioms ScottFourier.actual_singular_repulsive_pair_graph
