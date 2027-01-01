import RobinGaugeDerivativeHomogeneous
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

def centeredGauge (K : Region dim) (c : Point dim) (x : Point dim) :=
  radialGauge K c (x-c)

def shellCutoff (K : Region dim) (c : Point dim) (ε : ℝ) (x : Point dim) : ℝ :=
  min 1 (max 0 ((1-centeredGauge K c x)/ε))

theorem centered_gauge_interior (K : Region dim) {c : Point dim} (hc : c∈K.carrier) (x : Point dim) :
    centeredGauge K c x < 1 ↔ x∈K.carrier := by
  have H := SharpSteklov.steklov_gauge_interior K.convex.closure
    (by rwa [K.interiorClosure] : c∈interior (closure K.carrier)) (z:=x-c)
  rw [K.interiorClosure] at H
  simpa [centeredGauge,radialGauge,add_sub_cancel_left] using H

theorem shell_cutoff_bounds (K : Region dim) (c : Point dim) (ε : ℝ) (x : Point dim) :
    0≤shellCutoff K c ε x ∧ shellCutoff K c ε x≤1 := by
  unfold shellCutoff
  exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem shell_cutoff_outside (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {ε : ℝ} (hε : 0<ε) {x : Point dim} (hx : x∉K.carrier) :
    shellCutoff K c ε x = 0 := by
  have hG : 1≤centeredGauge K c x := le_of_not_gt (fun h=>
    hx ((centered_gauge_interior K hc x).1 h))
  have h : (1-centeredGauge K c x)/ε≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  simp [shellCutoff,max_eq_left h]

theorem shell_cutoff_one (K : Region dim) (c : Point dim)
    {ε : ℝ} (hε : 0<ε) {x : Point dim} (hx : centeredGauge K c x ≤ 1-ε) :
    shellCutoff K c ε x = 1 := by
  have h : 1≤(1-centeredGauge K c x)/ε := (le_div_iff₀ hε).2 (by linarith)
  have h0 : 0≤(1-centeredGauge K c x)/ε := zero_le_one.trans h
  simp [shellCutoff,max_eq_right h0,min_eq_left h]

theorem shell_cutoff_lipschitz (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (ε : ℝ) : ∃ L : ℝ≥0,LipschitzWith L (shellCutoff K c ε) := by
  obtain ⟨C,hC⟩ := radial_gauge_lipschitz K hc
  have h3 : LipschitzWith (‖ε⁻¹‖₊*C) (fun x=> (1-centeredGauge K c x)/ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := hC.dist_le_mul (x-c) (y-c)
    rw [dist_eq_norm,dist_eq_norm] at H
    rw [show x-c-(y-c)=x-y by abel] at H
    rw [Real.norm_eq_abs] at H
    rw [Real.dist_eq,←sub_div,show 1-centeredGauge K c x-(1-centeredGauge K c y)=
      -(centeredGauge K c x-centeredGauge K c y) by ring,abs_div,abs_neg,dist_eq_norm]
    rw [div_eq_mul_inv,←abs_inv,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,mul_assoc]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left H (abs_nonneg _))

  exact ⟨_,(h3.const_max 0).const_min 1⟩

theorem shell_cutoff_compact (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {ε : ℝ} (hε : 0<ε) : HasCompactSupport (shellCutoff K c ε) := by
  apply HasCompactSupport.intro K.compactClosure
  intro x hx
  exact shell_cutoff_outside K hc hε (fun h=>hx (subset_closure h))

#print axioms shell_cutoff_bounds
#print axioms shell_cutoff_lipschitz
#print axioms shell_cutoff_compact
end RobinFull
