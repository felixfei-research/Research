import MZFilteredGraphUniquenessDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem unweight_lp_locally_integrable (a : ℝ) (p : L2) : LocallyIntegrable (unweight a p) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hp := integrableOn_Lp_of_measure_ne_top p (s:=K) (by norm_num) (hK.measure_lt_top.ne)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (fun s : ℝ => Real.exp (a*s)) K from ((continuous_const.mul continuous_id).rexp).continuousOn)
  apply (hp.norm.const_mul M).mono'
  · exact (Continuous.aestronglyMeasurable (by fun_prop : Continuous (fun s : ℝ => Real.exp (a*s)))).smul hp.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    change ‖Real.exp (a*x) • p x‖≤_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg (p x))

theorem zero_primitive_implies_ae_zero_positive (r : ℝ → E)
    (hr : LocallyIntegrable r volume) (h : ∀ t≥0, primitive r t=0) :
    ∀ᵐ t : ℝ ∂volume, 0<t → r t=0 := by
  have hlin (L : E →L[ℝ] ℝ) : ∀ᵐ t : ℝ ∂volume, 0<t → L (r t)=0 := by
    have hL : LocallyIntegrable (fun t => L (r t)) volume := locallyIntegrable_iff.mpr
      (fun K hK => L.integrable_comp (hr.integrableOn_isCompact hK))
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hL] with t hd ht
    have he : (fun x => ∫ s in (0:ℝ)..x, L (r s)) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht : ∀ᶠ x in 𝓝 t, x ∈ Ioi (0:ℝ)) ?_
      intro x hx
      have hL' : IntervalIntegrable r volume 0 x :=
        intervalIntegrable_iff.mpr ((hr.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
      change (∫ s in (0:ℝ)..x, L (r s)) = 0
      rw [L.intervalIntegral_comp_comm hL']
      change L (primitive r x) = _
      rw [h x hx.le,map_zero]
    rw [← (hd 0).deriv,he.deriv_eq,deriv_const]
  let P (i : I) : E →L[ℝ] ℂ := (EuclideanSpace.proj i : E →L[ℂ] ℂ).restrictScalars ℝ
  have hRe := Filter.eventually_all.mpr (fun i : I => hlin (Complex.reCLM.comp (P i)))
  have hIm := Filter.eventually_all.mpr (fun i : I => hlin (Complex.imCLM.comp (P i)))
  filter_upwards [hRe,hIm] with t hr' hi' ht
  ext i
  apply Complex.ext
  · exact hr' i ht
  · exact hi' i ht

set_option maxHeartbeats 900000 in
theorem actual_zero_initial_graph_history_unique
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    (ρ : ℝ) (hρ : 0<ρ) (f r₀ r₁ : ℝ → E) (q₀ q₁ : ℝ → H)
    (hr₀ : LocallyIntegrable r₀ volume) (hr₁ : LocallyIntegrable r₁ volume)
    (h₀ : ZeroInitialGraphHistory U J ρ f r₀ q₀)
    (h₁ : ZeroInitialGraphHistory U J ρ f r₁ q₁) :
    (∀ t≥0,q₀ t=q₁ t) ∧ (∀ᵐ t : ℝ ∂volume,0<t → r₀ t=r₁ t) := by
  obtain ⟨hq₀,hq0,ho₀,hg₀⟩ := h₀
  obtain ⟨hq₁,hq1,ho₁,hg₁⟩ := h₁
  let q := fun t => q₀ t-q₁ t
  let r := fun t => r₀ t-r₁ t
  have hr : LocallyIntegrable r volume := hr₀.sub hr₁
  have hG (t : ℝ) (ht : 0≤t) : InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
      (q t+J ((ρ:ℂ) • primitive r t)) := by
    have h := (hg₀ t ht).sub (hg₁ t ht)
    unfold InGeneratorGraph at h ⊢
    have hfun : (fun s => q s+J (r s))=
      (fun s => (q₀ s+J (r₀ s))-(q₁ s+J (r₁ s))) := by
      funext s; unfold q r; rw [map_sub]; abel
    have h₀i : IntervalIntegrable r₀ volume 0 t :=
      intervalIntegrable_iff.mpr ((hr₀.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
    have h₁i : IntervalIntegrable r₁ volume 0 t :=
      intervalIntegrable_iff.mpr ((hr₁.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
    let j := J.toContinuousLinearMap
    have h₀j : IntervalIntegrable (fun s=>q₀ s+j (r₀ s)) volume 0 t :=
      (hq₀.intervalIntegrable 0 t).add (intervalIntegrable_iff.mpr (j.integrable_comp (intervalIntegrable_iff.mp h₀i)))
    have h₁j : IntervalIntegrable (fun s=>q₁ s+j (r₁ s)) volume 0 t :=
      (hq₁.intervalIntegrable 0 t).add (intervalIntegrable_iff.mpr (j.integrable_comp (intervalIntegrable_iff.mp h₁i)))
    have h0v : primitive (fun s=>q₀ s+J (r₀ s)-(q₁ s+J (r₁ s))) t =
      primitive (fun s=>q₀ s+J (r₀ s)) t-primitive (fun s=>q₁ s+J (r₁ s)) t :=
      intervalIntegral.integral_sub h₀j h₁j
    have h1v : primitive r t = primitive r₀ t-primitive r₁ t :=
      intervalIntegral.integral_sub h₀i h₁i
    rw [hfun,h0v,h1v]
    convert h using 1
    · ext s
      simp only [map_sub,Pi.sub_apply]
    · unfold q
      rw [smul_sub,show (ρ:ℂ) • primitive r₀ t-(ρ:ℂ) • primitive r₁ t =
        ((ρ:ℂ) • primitive r₀ t-primitive f t)-((ρ:ℂ) • primitive r₁ t-primitive f t) by abel,map_sub]
      abel
  have hs := zero_integrated_graph_history_vanishes U J hc h0 ρ hρ q r (hq₀.sub hq₁)
    (by simp [q,hq0 0 le_rfl,hq1 0 le_rfl])
    (fun t ht => (hr.integrableOn_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=t))).mono_set Ioc_subset_Icc_self)
    (fun t => by simp [q,map_sub,ho₀,ho₁]) hG
  refine ⟨fun t ht => sub_eq_zero.mp (hs t ht).1,?_⟩
  filter_upwards [zero_primitive_implies_ae_zero_positive r hr (fun t ht => (hs t ht).2)] with t ht hpos
  exact sub_eq_zero.mp (ht hpos)

#print axioms actual_zero_initial_graph_history_unique
end MZResidue
