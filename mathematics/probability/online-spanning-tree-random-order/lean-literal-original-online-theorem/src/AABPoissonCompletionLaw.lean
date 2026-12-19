import AABPoissonCompletionBound
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1600000

def completionReadout (n : ℕ) (z : ℝ×ℝ×ℝ) : ℝ :=
  Real.exp z.1*((4/(n:ℝ))*z.2.1+z.2.2)

theorem completionReadout_meas (n : ℕ) : Measurable (completionReadout n) :=
  (Real.continuous_exp.measurable.comp measurable_fst).mul
    ((measurable_const.mul (measurable_fst.comp measurable_snd)).add
      (measurable_snd.comp measurable_snd))

def poissonCompletionCostLaw : ℕ → SimpleGraph (Fin n) → Measure ℝ
  | 0,_ => Measure.dirac 0
  | b+1,G =>
      (↑(Fintype.card (CrossEdge G)) : ℝ≥0∞)⁻¹ •
        ∑ e : CrossEdge G, ((expMeasure (completionRate G)).prod
          (unitUniform.prod (poissonCompletionCostLaw b (completionMerge G e)))).map
            (completionReadout n)

theorem poissonCompletionCostLaw_probability {n : ℕ} (hn : 0<n) (b : ℕ)
    (G : SimpleGraph (Fin n)) (hG : components G=b+1) :
    IsProbabilityMeasure (poissonCompletionCostLaw b G) := by
  induction b generalizing G with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0:ℝ)))
  | succ b ih =>
    have hp := completionRate_lower (G:=G) hn
    have hc : (0:ℝ)<Fintype.card (CrossEdge G) := by
      by_contra! H
      have hz : (Fintype.card (CrossEdge G):ℝ)=0 := le_antisymm H (Nat.cast_nonneg _)
      rw [show components G - 1 = b+1 by omega,completionRate,hz,mul_zero] at hp
      have hh : (0:ℝ)<((b+1:ℕ):ℝ) := by positivity
      linarith
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    haveI : IsProbabilityMeasure (expMeasure (completionRate G)) :=
      isProbabilityMeasure_expMeasure (mul_pos (by positivity) hc)
    have hP (e : CrossEdge G) : IsProbabilityMeasure
        (((expMeasure (completionRate G)).prod
          (unitUniform.prod (poissonCompletionCostLaw b (completionMerge G e)))).map (completionReadout n)) := by
      have h := components_crossMerge_exact G e
      have he : components (completionMerge G e)=b+1 := by unfold completionMerge; omega
      letI := ih _ he
      exact Measure.isProbabilityMeasure_map (completionReadout_meas n).aemeasurable
    have hc' : (↑(Fintype.card (CrossEdge G)):ℝ≥0∞) ≠ 0 := by
      have H : 0<Fintype.card (CrossEdge G) := by exact_mod_cast hc
      exact_mod_cast H.ne'
    refine ⟨?_⟩
    rw [poissonCompletionCostLaw,Measure.smul_apply,smul_eq_mul,Measure.finset_sum_apply _ _ Set.univ]
    have H (e : CrossEdge G) : (((expMeasure (completionRate G)).prod
          (unitUniform.prod (poissonCompletionCostLaw b (completionMerge G e)))).map (completionReadout n)) Set.univ = 1 :=
      (hP e).measure_univ
    simp_rw [H]
    simp only [Finset.sum_const, nsmul_one, Finset.card_univ]
    exact ENNReal.inv_mul_cancel hc' (ENNReal.natCast_ne_top _)

theorem poissonCompletionCostLaw_integral {n : ℕ} (hn : 0<n) (b : ℕ)
    (G : SimpleGraph (Fin n)) (hG : components G=b+1) :
    Integrable id (poissonCompletionCostLaw b G) ∧
      (∫ x,x ∂poissonCompletionCostLaw b G) = normalizedPoissonCompletionCost b G := by
  induction b generalizing G with
  | zero => simp [poissonCompletionCostLaw,normalizedPoissonCompletionCost,integrable_dirac]
  | succ b ih =>
    let E := CrossEdge G
    let rate := completionRate G
    have hs : components G - 1 = b+1 := by omega
    have hRate := completionRate_lower (G:=G) hn
    rw [hs] at hRate
    have hp' : (0:ℝ)<((b+1:ℕ):ℝ) := by positivity
    have hp : 1<rate := by change 1<completionRate G; push_cast at hRate; linarith
    letI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure (zero_lt_one.trans hp)
    let ν (e : E) := poissonCompletionCostLaw b (completionMerge G e)
    let Ξ (e : E) := (expMeasure rate).prod (unitUniform.prod (ν e))
    let μ (e : E) := (Ξ e).map (completionReadout n)
    have he (e : E) : components (completionMerge G e)=b+1 := by
      have H := components_crossMerge_exact G e
      unfold completionMerge
      omega
    have hI (e : E) : Integrable (completionReadout n) (Ξ e) := by
      letI : IsProbabilityMeasure (ν e) := poissonCompletionCostLaw_probability hn b _ (he e)
      have hi : Integrable (fun p : ℝ×ℝ => (4/(n:ℝ))*p.1+p.2) (unitUniform.prod (ν e)) :=
        ((unitUniform_integrable_value.const_mul _).comp_fst (ν e)).add (((ih _ (he e)).1).comp_snd unitUniform)
      exact (expMeasure_exp_integrable hp).mul_prod hi
    have hμ (e : E) : Integrable id (μ e) := by
      exact (integrable_map_measure measurable_id.aestronglyMeasurable
        (completionReadout_meas n).aemeasurable).mpr (hI e)
    refine ⟨?_,?_⟩
    · unfold poissonCompletionCostLaw
      exact (integrable_finset_sum_measure.2 (fun e _ => hμ e)).smul_measure
        (ENNReal.inv_ne_top.mpr (by
          have hh : (0:ℝ)<Fintype.card E := by
            by_contra! hh
            have hz : (Fintype.card E:ℝ)=0 := le_antisymm hh (Nat.cast_nonneg _)
            change 1<(4/(n:ℝ))*Fintype.card E at hp
            rw [hz,mul_zero] at hp
            linarith
          have hH : 0<Fintype.card E := by exact_mod_cast hh
          exact_mod_cast hH.ne'))
    · let α : ℝ≥0∞ := (↑(Fintype.card E) : ℝ≥0∞)⁻¹
      change (∫ x : ℝ, x ∂α • ∑ e : E, μ e) = _
      change (∫ x, id x ∂α • ∑ e : E, μ e) = _
      rw [integral_smul_measure,integral_finset_sum_measure (fun i _ => hμ i)]
      have H (e : E) : (∫ x : ℝ, x ∂μ e) =
          (rate/(rate-1))*(2/(n:ℝ)+normalizedPoissonCompletionCost b (completionMerge G e)) := by
        letI : IsProbabilityMeasure (ν e) := poissonCompletionCostLaw_probability hn b _ (he e)
        unfold μ
        change (∫ x, id x ∂Measure.map (completionReadout n) (Ξ e)) = _
        rw [integral_map (completionReadout_meas n).aemeasurable measurable_id.aestronglyMeasurable]
        change (∫ p,Real.exp p.1*((4/(n:ℝ))*p.2.1+p.2.2) ∂Ξ e)=_
        unfold Ξ
        rw [integral_prod_mul (μ:=expMeasure rate) (ν:=unitUniform.prod (ν e)) Real.exp
          (fun p : ℝ×ℝ => (4/(n:ℝ))*p.1+p.2),expMeasure_exp_moment hp]
        congr 1
        have H1 : Integrable (fun x : ℝ => (4/(n:ℝ))*x) unitUniform :=
          unitUniform_integrable_value.const_mul _
        have hV := ih _ (he e)
        have hiV : Integrable (fun x : ℝ => x) (ν e) := hV.1
        rw [integral_add (H1.comp_fst (ν e)) (hiV.comp_snd unitUniform),integral_fun_fst,(integral_fun_snd (μ:=unitUniform) (ν:=ν e) (fun y : ℝ => y)),
          integral_const_mul,unitUniform_integral_value,hV.2]
        simp [Measure.real]
        ring
      change α.toReal • (∑ e : E, ∫ x : ℝ,x ∂μ e) = _
      simp_rw [H]
      rw [normalizedPoissonCompletionCost_succ b hp]
      change α.toReal * _ = _
      simp only [α,ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv,mul_comm]
      rfl
 
#print axioms poissonCompletionCostLaw_integral
