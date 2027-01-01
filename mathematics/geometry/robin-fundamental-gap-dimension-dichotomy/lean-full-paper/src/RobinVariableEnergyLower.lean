import RobinHausdorffTraceStrong
import RobinVariableWeakLift
import RobinAmbientCutRestrict
noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem ambient_restrict_mass_exact (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    (u : ∀ n,H1 (D n)) (v : BulkGraph A.carrier)
    (hM : Tendsto (fun n=>massMap A.carrier (ambientGraph (D n) A (u n))) atTop (𝓝 (massMap A.carrier v))) :
    ambientEmbed K A (massMap K.carrier (ambientRestrictGraph K A hKA v))=massMap A.carrier v := by
  rw [ambient_restrict_graph_mass,ambient_cut_restrict K A hKA]
  exact ambient_cut_limit_mass A D K hD (fun n=>massMap (D n).carrier (u n).val) _ hM

theorem variable_energy_lower (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (u : ∀ n,H1 (D n)) (v : BulkGraph A.carrier)
    (hw : ∀ L : BulkGraph A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientGraph (D n) A (u n))) atTop (𝓝 (L v)))
    {b : ℕ→ℝ} {B E : ℝ} (hb : Tendsto b atTop (𝓝 B))
    (hE : ∀ᶠ n in atTop,(∑ i : Fin dim,‖partialMap (D n).carrier i (u n).val‖^2)+b n≤E) :
    (∑ i : Fin dim,‖partialMap K.carrier i (ambientRestrictGraph K A hKA v)‖^2)+B≤E := by
  let T (i : Fin dim) : BulkGraph A.carrier→L[ℝ]ℝ :=
    (innerSL ℝ (partialMap A.carrier i v)).comp (partialMap A.carrier i)
  have ht : Tendsto (fun n=>∑ i : Fin dim,2*T i (ambientGraph (D n) A (u n))) atTop
      (𝓝 (∑ i : Fin dim,2*T i v)) := by
    apply tendsto_finset_sum
    intro i hi
    exact tendsto_const_nhds.mul (hw (T i))
  have hq (n : ℕ) (i : Fin dim) : 2*T i (ambientGraph (D n) A (u n))≤
      ‖partialMap (D n).carrier i (u n).val‖^2+‖partialMap A.carrier i v‖^2 := by
    have H := norm_sub_sq_real (partialMap A.carrier i v) (partialMap A.carrier i (ambientGraph (D n) A (u n)))
    have hnon := sq_nonneg ‖partialMap A.carrier i v-partialMap A.carrier i (ambientGraph (D n) A (u n))‖
    rw [ambient_graph_partial,ambient_embed_norm _ _ (hDA n)] at H
    change 2*⟪partialMap A.carrier i v,partialMap A.carrier i (ambientGraph (D n) A (u n))⟫_ℝ≤_
    rw [ambient_graph_partial] at hnon ⊢
    linarith
  have hlim := ht.add hb
  have H : ∀ᶠ n in atTop,(∑ i : Fin dim,2*T i (ambientGraph (D n) A (u n)))+b n ≤ E+∑ i : Fin dim,‖partialMap A.carrier i v‖^2 := by
    filter_upwards [hE] with n hn
    have Hn := Finset.sum_le_sum (fun i (_:i∈(Finset.univ : Finset (Fin dim)))=>hq n i)
    rw [Finset.sum_add_distrib] at Hn
    linarith
  have hl := le_of_tendsto hlim H
  have he (i : Fin dim) : T i v=‖partialMap A.carrier i v‖^2 := by
    change ⟪partialMap A.carrier i v,partialMap A.carrier i v⟫_ℝ=_
    exact real_inner_self_eq_norm_sq _
  simp_rw [he,←Finset.mul_sum] at hl
  have hr : (∑ i : Fin dim,‖partialMap K.carrier i (ambientRestrictGraph K A hKA v)‖^2) ≤
      ∑ i : Fin dim,‖partialMap A.carrier i v‖^2 := by
    apply Finset.sum_le_sum
    intro i hi
    rw [ambient_restrict_graph_partial]
    exact pow_le_pow_left₀ (norm_nonneg _) (endo_Lp_restrict_norm (Measure.restrict_mono hKA le_rfl) (partialMap A.carrier i v)) 2
  linarith
#print axioms ambient_restrict_mass_exact
#print axioms variable_energy_lower
end RobinFull
