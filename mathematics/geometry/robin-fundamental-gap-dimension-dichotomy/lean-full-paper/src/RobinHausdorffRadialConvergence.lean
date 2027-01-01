import RobinRadialClosure
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem hausdorff_radial_radius_tendsto (D : ℕ→Region dim) (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) (hcn : ∀ n,c∈(D n).carrier)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    (θ : Sphere dim) :
    Tendsto (fun n=>radialRadius (D n) c θ) atTop (𝓝 (radialRadius K c θ)) := by
  let r := radialRadius K c θ
  have hr : 0<r := radial_radius_pos K hc θ
  apply Metric.tendsto_atTop.mpr
  intro η hη
  let δ := min (r/2) (η/2)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδr : δ≤r/2 := min_le_left _ _
  have hδη : δ≤η/2 := min_le_right _ _
  have hLo : c+(r-δ)•θ.val∈K.carrier := (radial_mem_iff K hc θ (by linarith)).2 (by change r-δ<r;linarith)
  have hHi : c+(r+δ)•θ.val∉closure K.carrier := by
    intro hC
    have H := (radial_mem_closure_iff K hc θ (by positivity : 0≤r+δ)).1 hC
    change r+δ≤r at H
    linarith
  have H := region_hausdorff_compact_inside D K h {c+(r-δ)•θ.val} isCompact_singleton (singleton_subset_iff.mpr hLo)
  have H' := region_hausdorff_outside D K h hHi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.and H')
  refine ⟨N,fun n hn=>?_⟩
  have hL := (radial_mem_iff (D n) (hcn n) θ (by linarith : 0≤r-δ)).1 ((hN n hn).1 (mem_singleton _))
  have hU : radialRadius (D n) c θ≤r+δ := by
    by_contra! hU
    exact (hN n hn).2 ((radial_mem_iff (D n) (hcn n) θ (by positivity : 0≤r+δ)).2 hU)
  rw [Real.dist_eq,abs_lt]
  change -η<radialRadius (D n) c θ-r ∧ radialRadius (D n) c θ-r<η
  constructor <;> linarith

theorem hausdorff_radial_gauge_tendsto (D : ℕ→Region dim) (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) (hcn : ∀ n,c∈(D n).carrier)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    (x : Point dim) : Tendsto (fun n=>radialGauge (D n) c x) atTop (𝓝 (radialGauge K c x)) := by
  by_cases hx : x=0
  · subst x
    simp [radialGauge,SharpSteklov.steklovGauge]
  let θ : Sphere dim := ⟨‖x‖⁻¹ • x,by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hxθ : ‖x‖•θ.val=x := by
    change ‖x‖•(‖x‖⁻¹•x)=x
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  have hg (L : Region dim) : radialGauge L c x=‖x‖*(radialRadius L c θ)⁻¹ := by
    rw [radialRadius,inv_inv,←radial_gauge_smul L c (norm_nonneg _) θ.val,hxθ]
  simp_rw [hg]
  exact ((hausdorff_radial_radius_tendsto D K hc hcn h θ).inv₀ (radial_radius_pos K hc θ).ne').const_mul _
#print axioms hausdorff_radial_radius_tendsto
#print axioms hausdorff_radial_gauge_tendsto
end RobinFull
