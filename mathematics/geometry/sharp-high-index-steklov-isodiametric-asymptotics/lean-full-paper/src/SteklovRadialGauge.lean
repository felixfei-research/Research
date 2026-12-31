import SteklovConvexGauge

noncomputable section
open Set Metric
open scoped NNReal Pointwise Topology
namespace SharpSteklov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def steklovRadius (K : Set E) (c : E) (v : ℝ→E) (t : ℝ) : ℝ :=
  (steklovGauge K c (v t))⁻¹

def steklovChart (K : Set E) (c : E) (v : ℝ→E) (t : ℝ) : E :=
  c+steklovRadius K c v t • v t

theorem steklov_radius_bounds {K : Set E} (hK : Convex ℝ K) (hC : IsCompact K)
    {c : E} (hc : c ∈ interior K) (v : ℝ→E) {I : Set ℝ}
    (hI : IsCompact I) (hN : I.Nonempty) (hv : ContinuousOn v I)
    (hV : ∀ t∈I,v t≠0) :
    ∃ m M : ℝ,0<m∧∀ t∈I,m≤steklovGauge K c (v t)∧steklovGauge K c (v t)≤M := by
  obtain ⟨C,hC'⟩ := steklov_gauge_lipschitz hK hc
  have H : ContinuousOn (fun t=>steklovGauge K c (v t)) I :=
    hC'.continuous.comp_continuousOn hv
  obtain ⟨a,ha,hmin⟩ := hI.exists_isMinOn hN H
  obtain ⟨b,hb,hmax⟩ := hI.exists_isMaxOn hN H
  exact ⟨_,_,steklov_gauge_pos hC hc (hV a ha),fun t ht=>⟨hmin ht,hmax ht⟩⟩

theorem steklov_radius_pos_bounds {K : Set E} (hK : Convex ℝ K) (hC : IsCompact K)
    {c : E} (hc : c ∈ interior K) (v : ℝ→E) {I : Set ℝ}
    (hI : IsCompact I) (hN : I.Nonempty) (hv : ContinuousOn v I)
    (hV : ∀ t∈I,v t≠0) :
    ∃ m M : ℝ,0<m∧∀ t∈I,m≤steklovRadius K c v t∧steklovRadius K c v t≤M := by
  obtain ⟨a,b,ha,h⟩ := steklov_radius_bounds hK hC hc v hI hN hv hV
  obtain ⟨t,ht⟩ := hN
  have hb : 0<b := ha.trans_le ((h t ht).1.trans (h t ht).2)
  refine ⟨b⁻¹,a⁻¹,inv_pos.mpr hb,fun t ht=>?_⟩
  unfold steklovRadius
  exact ⟨inv_anti₀ (ha.trans_le (h t ht).1) (h t ht).2, inv_anti₀ ha (h t ht).1⟩

theorem steklov_radius_lipschitz {K : Set E} (hK : Convex ℝ K) (hC : IsCompact K)
    {c : E} (hc : c ∈ interior K) (v : ℝ→E) {I : Set ℝ} {L : ℝ≥0}
    (hI : IsCompact I) (hN : I.Nonempty) (hv : LipschitzOnWith L v I)
    (hV : ∀ t∈I,v t≠0) :
    ∃ C : ℝ≥0,LipschitzOnWith C (steklovRadius K c v) I := by
  obtain ⟨a,b,ha,h⟩ := steklov_radius_bounds hK hC hc v hI hN hv.continuousOn hV
  obtain ⟨D,hD⟩ := steklov_gauge_lipschitz hK hc
  let A := D*L
  have H := hD.comp_lipschitzOnWith hv
  refine ⟨((A:ℝ)/a^2).toNNReal, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hp := ha.trans_le (h x hx).1
  have hq := ha.trans_le (h y hy).1
  have H' := H.dist_le_mul x hx y hy
  simp only [Real.dist_eq,NNReal.coe_mul] at H'
  have hprod : a^2≤steklovGauge K c (v x)*steklovGauge K c (v y) := by
    rw [pow_two]
    exact mul_le_mul (h x hx).1 (h y hy).1 ha.le hp.le
  change |(steklovGauge K c (v x))⁻¹-(steklovGauge K c (v y))⁻¹|≤
    (↑((↑A:ℝ)/a^2).toNNReal : ℝ)*dist x y
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [inv_sub_inv hp.ne' hq.ne',abs_div,abs_of_pos (mul_pos hp hq)]
  rw [abs_sub_comm]
  calc
    _ ≤ ((D:ℝ)*L*|x-y|)/(steklovGauge K c (v x)*steklovGauge K c (v y)) :=
      div_le_div_of_nonneg_right H' (mul_pos hp hq).le
    _ ≤ ((D:ℝ)*L*|x-y|)/a^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ = _ := by rw [Real.dist_eq]; dsimp [A]; push_cast; ring

#print axioms steklov_radius_bounds
#print axioms steklov_radius_pos_bounds
#print axioms steklov_radius_lipschitz
end SharpSteklov
