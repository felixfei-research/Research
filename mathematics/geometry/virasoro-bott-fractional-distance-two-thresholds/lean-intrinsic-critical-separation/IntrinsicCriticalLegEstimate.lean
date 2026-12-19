import IntrinsicCriticalNormContinuity

open Set Filter Topology Function MeasureTheory

noncomputable section
namespace VirasoroCritical

theorem sqrt_energy_from_initial
    {T C : ℝ} (hT : 0≤T) (hC : 0≤C)
    {U u E e : ℝ→ℝ}
    (hUc : ContinuousOn U (Icc 0 T)) (hEc : ContinuousOn E (Icc 0 T))
    (hU : ∀ t ∈ Ioo 0 T, HasDerivAt U (u t) t)
    (hE : ∀ t ∈ Ioo 0 T, HasDerivAt E (e t) t)
    (hU0 : U 0=0) (hUpos : ∀ t ∈ Icc 0 T, 0≤U t)
    (hupos : ∀ t ∈ Icc 0 T, 0≤u t) (hEpos : ∀ t, 0≤E t)
    (hdiff : ∀ t ∈ Ioo 0 T, e t ≤ 2*u t*Real.sqrt (E t)+2*C*u t*E t) :
    Real.sqrt (E T) ≤ (Real.sqrt (E 0)+U T)*Real.exp (C*U T) := by
  have he (δ : ℝ) (hδ : 0<δ) :
      Real.sqrt (E T+δ^2) ≤ (Real.sqrt (E 0+δ^2)+U T)*Real.exp (C*U T) := by
    let B := fun t => Real.sqrt (E t+δ^2)
    have hB2 (t : ℝ) : B t^2=E t+δ^2 :=
      Real.sq_sqrt (add_nonneg (hEpos t) (sq_nonneg _))
    have hb (t : ℝ) : 0<B t := Real.sqrt_pos.mpr (by have := hEpos t; positivity)
    have hB (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt B (e t/(2*B t)) t := by
      simpa [B] using ((hE t ht).add_const (δ^2)).sqrt (by have := hEpos t; positivity)
    have hdom (t : ℝ) : Real.sqrt (E t)≤B t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hBc : ContinuousOn B (Icc 0 T) := (hEc.add continuousOn_const).sqrt
    apply piecewise_transport_comparison ∅ hT hC hUc hBc (fun t ht _=>hU t ht)
      (fun t ht _=>hB t ht) hU0 hUpos hupos
    intro t ht _
    have ht' := Ioo_subset_Icc_self ht
    apply (div_le_iff₀ (by have := hb t; positivity)).2
    have H1 := mul_le_mul_of_nonneg_left (hdom t) (show 0 ≤ 2*u t by have := hupos t ht'; positivity)
    have H2 := mul_le_mul_of_nonneg_left (show E t ≤ B t^2 by rw [hB2]; exact le_add_of_nonneg_right (sq_nonneg _))
      (show 0≤2*C*u t by have := hupos t ht'; positivity)
    nlinarith [hdiff t ht]
  have h0 : Continuous (fun δ : ℝ => Real.sqrt (E T+δ^2)) := by fun_prop
  have h1 : Continuous (fun δ : ℝ => (Real.sqrt (E 0+δ^2)+U T)*Real.exp (C*U T)) := by fun_prop
  have ht0 : Tendsto (fun δ : ℝ => Real.sqrt (E T+δ^2)) (𝓝[>] 0) (𝓝 (Real.sqrt (E T))) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using
      h0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
  have ht1 : Tendsto (fun δ : ℝ => (Real.sqrt (E 0+δ^2)+U T)*Real.exp (C*U T))
      (𝓝[>] 0) (𝓝 ((Real.sqrt (E 0)+U T)*Real.exp (C*U T))) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using
      h1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
  exact le_of_tendsto_of_tendsto ht0 ht1
    (mem_of_superset self_mem_nhdsWithin (fun δ hδ => he δ hδ))

end VirasoroCritical
