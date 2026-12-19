import RobinSmoothDiameter
import Mathlib.Analysis.Convex.Gauge

open Set Filter Topology
open scoped Pointwise

noncomputable section
namespace RobinSmoothing
open RobinThin

theorem approximant_gauge_squeeze (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ)
    (x : ThinPoint k) :
    gauge (thinCutCube k D ε) x ≤ gauge (approximant k D ε n) x ∧
    gauge (approximant k D ε n) x ≤ (shrink n)⁻¹ * gauge (thinCutCube k D ε) x := by
  have hsub := approximant_sandwich k hD hε n
  have hvol : Absorbent ℝ (approximant k D ε n) :=
    absorbent_nhds_zero ((expBody_open _ _).mem_nhds (approximant_at_origin k hD hε n))
  let P := thinCutCube k D ε
  have hscaled : Absorbent ℝ (shrink n • P) := by
    apply absorbent_nhds_zero
    have hone : IsOpen ((fun x : ThinPoint k => shrink n • x) '' P) :=
      (isOpenMap_smul₀ (shrink_range n).1.ne') _ (thinCutCube_isOpen k D ε)
    exact hone.mem_nhds ⟨0,thinCutCube_origin k hD hε,smul_zero _⟩
  refine ⟨gauge_mono hvol hsub.2 x,?_⟩
  have hU := gauge_mono hscaled hsub.1 x
  rwa [gauge_smul_left_of_nonneg (shrink_range n).1.le] at hU

theorem actual_radial_gauges_converge (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (x : ThinPoint k) :
    Tendsto (fun n => gauge (approximant k D ε n) x) atTop
      (𝓝 (gauge (thinCutCube k D ε) x)) := by
  have hs := (shrink_tendsto.inv₀ one_ne_zero).mul_const (gauge (thinCutCube k D ε) x)
  simp only [inv_one,one_mul] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun n => (approximant_gauge_squeeze k hD hε n x).1)
    (fun n => (approximant_gauge_squeeze k hD hε n x).2)

theorem exp_thickness_tendsto_zero {c : ℝ} (hc : 0<c) :
    Tendsto (fun ε : ℝ => Real.exp (-c/Real.sqrt ε)) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hh : Tendsto Real.sqrt (𝓝 0) (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt
      rw [Real.sqrt_zero] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0<x)
      exact Real.sqrt_pos.mpr hx
  have ht := hs.inv_tendsto_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
  simp only [← div_eq_mul_inv] at ht
  exact Real.tendsto_exp_atBot.comp ht

#print axioms actual_radial_gauges_converge
#print axioms exp_thickness_tendsto_zero
end RobinSmoothing
