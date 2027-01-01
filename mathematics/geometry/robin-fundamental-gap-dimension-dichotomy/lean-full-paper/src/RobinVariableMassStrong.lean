import RobinVariableMassCauchy
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
theorem strong_of_cauchy_weak (u : ℕ→H) (v : H) (hc : CauchySeq u)
    (hw : ∀ L : H→L[ℝ]ℝ,Tendsto (fun n=>L (u n)) atTop (𝓝 (L v))) :
    Tendsto u atTop (𝓝 v) := by
  obtain ⟨w,hW⟩:=cauchySeq_tendsto_of_complete hc
  let L := innerSL ℝ (w-v)
  have H := tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp hW) (hw L)
  change ⟪w-v,w⟫_ℝ=⟪w-v,v⟫_ℝ at H
  have H' : ⟪w-v,w-v⟫_ℝ=0 := by rw [inner_sub_right,H,sub_self]
  rw [real_inner_self_eq_norm_sq] at H'
  have he : w=v := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w-v)]))
  rwa [←he]

variable {dim : ℕ}
theorem variable_mass_strong (A : Region dim) (D : ℕ→Region dim) (D₀ : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hball : ∀ n,ball c r⊆(D n).carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator D₀ z)))
    (u : ∀ n,H1 (D n)) (M : ℝ) (hM : ∀ n,‖u n‖≤M)
    (v : BulkL2 A.carrier) (hv : ‖v‖≤M)
    (hw : ∀ L : BulkL2 A.carrier→L[ℝ]ℝ,
      Tendsto (fun n=>L (ambientEmbed (D n) A (massMap (D n).carrier (u n).val))) atTop (𝓝 (L v))) :
    Tendsto (fun n=>ambientEmbed (D n) A (massMap (D n).carrier (u n).val)) atTop (𝓝 v) :=
  strong_of_cauchy_weak _ _ (variable_mass_cauchy A D D₀ hDA hr hR hball hRadius hD u M hM v hv hw) hw
#print axioms strong_of_cauchy_weak
#print axioms variable_mass_strong
end RobinFull
