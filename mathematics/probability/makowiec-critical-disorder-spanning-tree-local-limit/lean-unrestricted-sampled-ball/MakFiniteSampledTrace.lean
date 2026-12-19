import MakSampledEq4
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω V E : Type*} [mΩ : MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E]

noncomputable def tailConductance (N : Network V E) (p : E→Prop) : ℝ≥0∞ :=
  ∑ e,if p e then ENNReal.ofReal (N.conductance e) else 0

theorem finite_sum_long_incident_conductance (N : Network V E) (p : E→Prop)
    (hloop : ∀ e,p e→N.head e≠N.tail e) :
    (∑ v,incidentCost N p v)=2*tailConductance N p := by
  classical
  unfold incidentCost tailConductance
  simp_rw [tsum_fintype]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases hp : p e
  · have h (v : V) : (if p e ∧ (N.head e=v ∨ N.tail e=v) then ENNReal.ofReal (N.conductance e) else 0) =
        (if N.head e=v then ENNReal.ofReal (N.conductance e) else 0)+
        (if N.tail e=v then ENNReal.ofReal (N.conductance e) else 0) := by
      by_cases hh : N.head e=v <;> by_cases ht : N.tail e=v <;> simp [hp,hh,ht]
      exact (hloop e hp (hh.trans ht.symm)).elim
    simp_rw [h]
    rw [sum_add_distrib]
    simp [hp,sum_ite_eq,two_mul]
  · simp [hp]

/-- Eq. (4) with the two trace terms expressed as nonnegative integrals.
Both double counting identities are derived for the same random network.
Loops are not counted as physical long edges. -/
theorem finite_sampled_long_edge_eq4 (μ : Measure Ω) [IsFiniteMeasure μ]
    (N : Ω→Network V E) (p : Ω→E→Prop) (m : Ω→E→Bool) (o : Ω→V)
    (env : {m : MeasurableSpace Ω // m≤mΩ})
    (hP : ∀ e,@MeasurableSet Ω env.val {ω | p ω e ∧ ((N ω).head e=o ω ∨ (N ω).tail e=o ω)})
    (hm : ∀ e,Measurable (fun ω => m ω e))
    (hK : ∀ e,Measurable (fun ω => wiredKernel (N ω) e e))
    (hKn : ∀ ω e,0≤wiredKernel (N ω) e e) (hKb : ∀ ω e,wiredKernel (N ω) e e≤1)
    (hLaw : HasConditionalTransfer μ m (fun ω => wiredKernel (N ω)) env.val)
    {ε : ℝ} (hε : 0<ε)
    (hLoss : Measurable (fun ω => incidentProjectionLoss (N ω) ε (o ω)))
    (hCost : Measurable (fun ω => incidentCost (N ω) (p ω) (o ω)))
    (hTail : Measurable (fun ω => tailConductance (N ω) (p ω)))
    (hTr : Measurable (fun ω => ∑ e,ENNReal.ofReal (wiredKernel (N ω) e e-regularizedKernel (N ω) ε e e)))
    (hloop : ∀ ω e,p ω e→(N ω).head e≠(N ω).tail e)
    (hCount : Fintype.card V≠0)
    (hRoot : (∫⁻ ω,incidentProjectionLoss (N ω) ε (o ω) ∂μ) =
      ∫⁻ ω,uniformRootAverage (incidentProjectionLoss (N ω) ε) ∂μ)
    (hRootCost : (∫⁻ ω,incidentCost (N ω) (p ω) (o ω) ∂μ) =
      ∫⁻ ω,uniformRootAverage (incidentCost (N ω) (p ω)) ∂μ) :
    (∫⁻ ω,sampledLongCount N p m o ω ∂μ) ≤
      (2/(Fintype.card V:ℝ≥0∞)) * (∫⁻ ω,∑ e,
        ENNReal.ofReal (wiredKernel (N ω) e e-regularizedKernel (N ω) ε e e) ∂μ) +
      (ENNReal.ofReal (4/ε)/(Fintype.card V:ℝ≥0∞)) * ∫⁻ ω,tailConductance (N ω) (p ω) ∂μ := by
  classical
  have h := sampled_long_edge_bound μ N p m o env hP hm hK hKn hKb hLaw hε hLoss hCost
  rw [hRoot,hRootCost] at h
  have hM : (2/(Fintype.card V:ℝ≥0∞)) ≠ ∞ :=
    ENNReal.div_ne_top (by norm_num) (by exact_mod_cast hCount)
  have he (x : ℝ≥0∞) : 2*x/(Fintype.card V:ℝ≥0∞) = (2/(Fintype.card V:ℝ≥0∞))*x := by
    simp only [div_eq_mul_inv]; ac_rfl
  simp_rw [uniformRootAverage,fun ω => finite_projection_incident_sum_loopless (N ω) hε,
    fun ω => finite_sum_long_incident_conductance (N ω) (p ω) (hloop ω),he] at h
  rw [lintegral_const_mul' _ _ hM,lintegral_const_mul' _ _ hM] at h
  convert h using 2
  have hc : ENNReal.ofReal (4/ε)= ENNReal.ofReal (2/ε)*2 := by
    rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by positivity : 0≤2/ε)]
    congr 1
    ring
  rw [hc]
  simp only [div_eq_mul_inv]
  ac_rfl
end MakWindow
