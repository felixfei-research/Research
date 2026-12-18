import MZObservedGraphCauchyDraft
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem finite_zero_integrated_graph_history_vanishes
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    (ρ T : ℝ) (hρ : 0<ρ) (hT : 0<T) (q : ℝ → H) (r : ℝ → E)
    (hq : Continuous q) (_hq0 : q 0=0)
    (hr : ∀ t≥0, IntegrableOn r (Ioc 0 t) volume)
    (horth : ∀ t,J.toContinuousLinearMap.adjoint (q t)=0)
    (hgraph : ∀ t∈Icc 0 T, InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
        (q t+J ((ρ:ℂ) • primitive r t))) :
    ∀ t∈Icc 0 T, q t=0 ∧ primitive r t=0 := by
  let j : E →L[ℂ] H := J.toContinuousLinearMap
  let p : H →L[ℂ] E := j.adjoint
  let X := primitive q
  let R := primitive r
  have hX (t : ℝ) : HasDerivAt X (q t) t := continuous_primitive_deriv q hq t
  have hpX (t : ℝ) (ht : 0≤t) : p (X t)=0 := by
    unfold X primitive
    rw [←p.intervalIntegral_comp_comm (hq.intervalIntegrable 0 t)]
    simp only [show ∀ s, p (q s) = 0 from horth, intervalIntegral.integral_zero]
  have hE (t : ℝ) (ht : t∈Icc 0 T) : (inner ℂ (X t) (q t)).re+ρ*‖R t‖^2≤0 := by
    have h := hgraph t ht
    rw [primitive_add_observed J t ht.1 q r hq (hr t ht.1)] at h
    have hN := generatorGraph_dissipative U hc h0 h
    change (inner ℂ (X t+j (R t)) (q t+j ((ρ:ℂ) • R t))).re ≤0 at hN
    have he₁ : inner ℂ (j (R t)) (q t)=0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right,show p (q t)=0 from horth t,inner_zero_right]
    have he₂ : inner ℂ (X t) (j ((ρ:ℂ) • R t))=0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left,hpX t ht.1,inner_zero_left]
    rw [inner_add_left,inner_add_right,inner_add_right,he₁,he₂,add_zero,zero_add] at hN
    change (inner ℂ (X t) (q t)+inner ℂ (J (R t)) (J ((ρ:ℂ) • R t))).re≤0 at hN
    rw [J.inner_map_map,inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.add_re] at hN
    have he : ((ρ:ℂ)*(‖R t‖:ℂ)^2).re=ρ*‖R t‖^2 := by simp [pow_two,Complex.mul_re]
    change (inner ℂ (X t) (q t)).re+((ρ:ℂ)*(‖R t‖:ℂ)^2).re≤0 at hN
    simpa only [he] using hN
  let e := fun t => ‖X t‖^2
  have he (t : ℝ) : HasDerivAt e (2*(inner ℂ (X t) (q t)).re) t := by
    letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
    simpa only [e,real_inner_eq_re_inner ℂ] using (hX t).norm_sq
  have hAnt : AntitoneOn e (Icc (0:ℝ) T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (he t).continuousAt.continuousWithinAt)
      (fun t _ => (he t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(he t).deriv]
    have hi : t∈Icc 0 T := interior_subset ht
    linarith [hE t hi,mul_nonneg hρ.le (sq_nonneg ‖R t‖)]
  have hX0 (t : ℝ) (ht : t∈Icc 0 T) : X t=0 := by
    have hn := hAnt (a:=0) (b:=t) ⟨le_rfl,hT.le⟩ ht ht.1
    have he0 : e 0=0 := by simp [e,X,primitive]
    rw [he0] at hn
    exact norm_eq_zero.mp (by nlinarith [show ‖X t‖^2≤0 from hn])
  have hqi (t : ℝ) (ht : t∈Ioo 0 T) : q t=0 := by
    have hE : X =ᶠ[𝓝 t] (fun _ => (0:H)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht : ∀ᶠ y in 𝓝 t, y∈Ioo 0 T)
        (fun y hy => hX0 y (Ioo_subset_Icc_self hy))
    rw [← (hX t).deriv,hE.deriv_eq,deriv_const]
  have hcq : IsClosed {s | q s=0} := isClosed_eq hq continuous_const
  have hsub := hcq.closure_subset_iff.mpr (show Ioo (0:ℝ) T ⊆ {s | q s=0} from hqi)
  rw [closure_Ioo hT.ne] at hsub
  intro t ht
  refine ⟨hsub ht,?_⟩
  have hN := hE t ht
  rw [hX0 t ht,inner_zero_left,Complex.zero_re,zero_add] at hN
  change R t=0
  apply norm_eq_zero.mp
  by_contra hh
  exact (not_lt_of_ge hN) (mul_pos hρ (sq_pos_of_ne_zero hh))

theorem feedback_primitive_zero_ae_finite (r : ℝ → E) (hr : LocallyIntegrable r volume)
    (T : ℝ) (hT : 0<T) (h : ∀ t∈Icc 0 T, primitive r t=0) :
    r=ᵐ[volume.restrict (Ioc 0 T)] 0 := by
  let R := (Iic T).indicator r
  have hR : LocallyIntegrable R volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    exact (hr.integrableOn_isCompact hK).indicator measurableSet_Iic
  have hsame (t : ℝ) (ht : t∈Icc 0 T) : primitive R t=primitive r t := by
    unfold primitive
    apply intervalIntegral.integral_congr
    intro s hs
    exact indicator_of_mem (show s∈Iic T from (show s∈Icc (0:ℝ) t by simpa [uIcc_of_le ht.1] using hs).2.trans ht.2) r
  have hZ (t : ℝ) (ht : 0≤t) : primitive R t=0 := by
    by_cases hnt : t≤T
    · exact (hsame t ⟨ht,hnt⟩).trans (h t ⟨ht,hnt⟩)
    · have hlt : T ≤ t := (lt_of_not_ge hnt).le
      have he : (∫ s in T..t, R s)=0 := by
        rw [intervalIntegral.integral_of_le hlt]
        trans ∫ s in Ioc T t, (0:E)
        · apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact indicator_of_notMem (show s∉Iic T from not_le.mpr hs.1) r
        · simp
      change (∫ s in (0:ℝ)..t, R s)=0
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (locInt_interval _ hR 0 T) (locInt_interval _ hR T t), he,add_zero]
      exact (hsame T ⟨hT.le,le_rfl⟩).trans (h T ⟨hT.le,le_rfl⟩)
  filter_upwards [(zero_primitive_implies_ae_zero_positive R hR hZ).filter_mono
      (ae_mono Measure.restrict_le_self),ae_restrict_mem measurableSet_Ioc] with s hs hs'
  change r s=0
  simpa [R,indicator_of_mem (show s∈Iic T from hs'.2) r] using hs hs'.1

#print axioms finite_zero_integrated_graph_history_vanishes
#print axioms feedback_primitive_zero_ae_finite
end MZResidue
