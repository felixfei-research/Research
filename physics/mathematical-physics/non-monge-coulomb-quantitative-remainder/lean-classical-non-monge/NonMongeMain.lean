import NonMongeCoulomb
open MeasureTheory Set
open scoped ENNReal
namespace NonMongeCoulomb

variable {S : Type*} [MeasurableSpace S]

/-- Precise contact-geometry input from the cited Coulomb construction.
The comparison and all optimizer/Monge conclusions are derived. -/
structure ContactData (C : Charts S) (μ : Measure S) where
  u : X → ℝ
  measurable_u : Measurable u
  integrable_u : Integrable u (target C μ)
  below : ∀ q, inside C q → coulomb q ≠ ∞ → dual u q ≤ (coulomb q).toReal
  tight : ∀ q, contact C q → coulomb q ≠ ∞ ∧ (coulomb q).toReal = dual u q
  only : ∀ q, inside C q → coulomb q ≠ ∞ → (coulomb q).toReal = dual u q → contact C q

def graph (T U : X → X) (x : X) : Config := (x,T x,U x)

theorem measurable_graph {T U : X → X} (hT : Measurable T) (hU : Measurable U) :
    Measurable (graph T U) := measurable_id.prodMk (hT.prodMk hU)

theorem plan_feasible (C : Charts S) (μ : Measure S) :
    feasible (target C μ) (optimalPlan C μ) :=
  ⟨optimalPlan_marginal₁ C μ,optimalPlan_marginal₂ C μ,optimalPlan_marginal₃ C μ⟩

theorem plan_value (C : Charts S) (μ : Measure S) (D : ContactData C μ) :
    cost (optimalPlan C μ) ≠ ∞ ∧
      (cost (optimalPlan C μ)).toReal = 3*(∫ x,D.u x ∂target C μ) := by
  have hD : ∀ᵐ q ∂optimalPlan C μ, coulomb q ≠ ∞ ∧ (coulomb q).toReal = dual D.u q := by
    apply plan_ae_of_patterns C μ
    · exact ((measurableSet_eq (a := (∞:ℝ≥0∞))).compl.preimage measurable_coulomb).inter
        (measurableSet_eq_fun measurable_coulomb.ennreal_toReal (measurable_dual D.measurable_u))
    · intro p hp x
      exact D.tight _ ⟨p,hp,x,rfl⟩
  obtain ⟨hi,he⟩ := dual_integral (target C μ) (optimalPlan C μ) (plan_feasible C μ)
    D.measurable_u D.integrable_u
  have hc : Integrable (fun q => (coulomb q).toReal) (optimalPlan C μ) :=
    hi.congr (hD.mono fun _ h => h.2.symm)
  have hf := hD.mono fun _ h => h.1
  refine ⟨(integrable_toReal_iff measurable_coulomb.aemeasurable hf).1 hc,?_⟩
  rw [cost,← integral_toReal measurable_coulomb.aemeasurable (hf.mono fun _ h => lt_top_iff_ne_top.2 h),
    integral_congr_ae (hD.mono fun _ h => h.2), he]

theorem minimum_and_contact (C : Charts S) (μ : Measure S) (D : ContactData C μ)
    (γ : Measure Config) (hf : feasible (target C μ) γ) :
    cost (optimalPlan C μ) ≤ cost γ ∧
    (cost γ = cost (optimalPlan C μ) →
      ∀ᵐ q ∂γ, coulomb q ≠ ∞ ∧ (coulomb q).toReal = dual D.u q) := by
  obtain ⟨hopt,hval⟩ := plan_value C μ D
  by_cases htop : cost γ = ∞
  · exact ⟨htop ▸ le_top, fun h => (hopt (h.symm.trans htop)).elim⟩
  have hfin := ae_lt_top measurable_coulomb htop
  obtain ⟨hi,he⟩ := dual_integral _ γ hf D.measurable_u D.integrable_u
  have hc := integrable_toReal_of_lintegral_ne_top measurable_coulomb.aemeasurable htop
  have hb : ∀ᵐ q ∂γ, dual D.u q ≤ (coulomb q).toReal := by
    filter_upwards [feasible_ae_inside C μ γ hf,hfin] with q hq hq'
    exact D.below q hq hq'.ne
  have hintegral : (∫ q, (coulomb q).toReal ∂γ) = (cost γ).toReal :=
    integral_toReal measurable_coulomb.aemeasurable hfin
  have hle := integral_mono_ae hi hc hb
  rw [he,hintegral,← hval] at hle
  refine ⟨(ENNReal.toReal_le_toReal hopt htop).1 hle,?_⟩
  intro hmin
  have hsl : Integrable (fun q => (coulomb q).toReal - dual D.u q) γ := hc.sub hi
  have hs : 0 ≤ᵐ[γ] fun q => (coulomb q).toReal - dual D.u q := hb.mono (fun _ h => sub_nonneg.mpr h)
  have hz : (∫ q, (coulomb q).toReal-dual D.u q ∂γ) = 0 := by
    calc
      _ = (∫ q, (coulomb q).toReal ∂γ) - ∫ q, dual D.u q ∂γ := integral_sub hc hi
      _ = 0 := by rw [hintegral,he,hmin,hval,sub_self]
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hs hsl).1 hz
  filter_upwards [hfin,hzero] with q hq hq'
  exact ⟨hq.ne,sub_eq_zero.mp hq'⟩

/-- The source of this statement is the actual Coulomb cost, the actual branch
mixture on triples in ℝ³, and all three true marginals. No deterministic
candidate is assumed to follow a branch before optimality is derived. -/
theorem modified_data_no_monge (C : Charts S) (μ : Measure S) [IsProbabilityMeasure μ]
    (D : ContactData C μ) :
    feasible (target C μ) (optimalPlan C μ) ∧
    (∀ γ : Measure Config, feasible (target C μ) γ → cost (optimalPlan C μ) ≤ cost γ) ∧
    (∀ γ : Measure Config, feasible (target C μ) γ → cost γ = cost (optimalPlan C μ) →
      ∀ᵐ q ∂γ, contact C q) ∧
    ¬ ∃ T U : X → X, Measurable T ∧ Measurable U ∧
      feasible (target C μ) ((target C μ).map (graph T U)) ∧
      cost ((target C μ).map (graph T U)) = cost (optimalPlan C μ) := by
  refine ⟨plan_feasible C μ,fun γ hf => (minimum_and_contact C μ D γ hf).1,?_,?_⟩
  · intro γ hf he
    filter_upwards [feasible_ae_inside C μ γ hf,(minimum_and_contact C μ D γ hf).2 he] with q hq hct
    exact D.only q hq hct.1 hct.2
  · rintro ⟨T,U,hT,hU,hf,hv⟩
    let ρ := target C μ
    let γ := ρ.map (graph T U)
    have hγ := (minimum_and_contact C μ D γ hf).2 hv
    have him := feasible_ae_inside C μ γ hf
    have hP : MeasurableSet {q | inside C q ∧ coulomb q ≠ ∞ ∧ (coulomb q).toReal = dual D.u q} := by
      exact (((mf₁ (measurable_labels C)).inter ((mf₂ (measurable_labels C)).inter (mf₃ (measurable_labels C)))).inter
        (((measurableSet_eq (a := (∞:ℝ≥0∞))).compl.preimage measurable_coulomb).inter
        (measurableSet_eq_fun measurable_coulomb.ennreal_toReal (measurable_dual D.measurable_u))))
    have hrho := (ae_map_iff (measurable_graph hT hU).aemeasurable hP).1 (him.and hγ)
    have hpres : ρ.map T = ρ := (Measure.map_map mf₂ (measurable_graph hT hU)).symm.trans hf.2.1
    apply no_deterministic_second C μ T hT hpres
    have hs : ∀ᵐ s ∂μ, inside C (graph T U (C.site 0 s)) ∧
        coulomb (graph T U (C.site 0 s)) ≠ ∞ ∧
        (coulomb (graph T U (C.site 0 s))).toReal = dual D.u (graph T U (C.site 0 s)) := by
      apply (ae_map_iff (C.embed 0).measurable.aemeasurable ((measurable_graph hT hU) hP)).1
      change ∀ᵐ x ∂siteMeasure C μ 0, inside C (graph T U x) ∧ _ ∧ _
      unfold ρ target at hrho
      rw [Measure.ae_smul_measure_iff (by norm_num : (1/12:ℝ≥0∞) ≠ 0)] at hrho
      simp only [ae_add_measure_iff] at hrho
      aesop
    filter_upwards [hs] with s hs
    exact contact_second_same_base C (D.only _ hs.1 hs.2.1 hs.2.2)

#print axioms plan_value
#print axioms minimum_and_contact
#print axioms modified_data_no_monge
end NonMongeCoulomb
