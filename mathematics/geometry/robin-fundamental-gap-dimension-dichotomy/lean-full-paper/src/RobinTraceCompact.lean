import RobinActualTraceExtension
import RobinCompactMass
noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 3000000

theorem H1_trace_strong_of_mass (K : CenteredRegion dim)
    (u : ℕ→H1 K.region) (v : H1 K.region) (M : ℝ)
    (hM : ∀ n,‖u n‖≤M) (hv : ‖v‖≤M)
    (h : Tendsto (fun n=>H1Mass K.region (u n)) atTop (𝓝 (H1Mass K.region v))) :
    Tendsto (fun n=>H1Trace K (u n)) atTop (𝓝 (H1Trace K v)) := by
  obtain ⟨A,B,hA,hB,HB⟩:=H1_trace_interpolation K
  have hM0 := (norm_nonneg _).trans hv
  apply Metric.tendsto_atTop.mpr
  intro η hη
  let δ:=min (1/2:ℝ) (η^2/(16*(B+1)*(M^2+1)))
  have hδ : 0<δ:=lt_min (by norm_num) (by positivity)
  have hδ1 : δ≤1/2:=min_le_left _ _
  have hδ2 : δ*(16*(B+1)*(M^2+1))≤η^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let C:=A/δ+1
  have hC : 0<C:=by dsimp [C];positivity
  let ζ:=η/(2*Real.sqrt C)
  have hζ : 0<ζ:=by dsimp [ζ];positivity
  have hζeq : C*ζ^2=η^2/4 := by dsimp [ζ];rw [div_pow,mul_pow,Real.sq_sqrt hC.le];field_simp [hC.ne']; ring
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp h ζ hζ
  refine ⟨N,fun n hn=>?_⟩
  let w:=u n-v
  have hw : ‖w‖≤2*M:=(norm_sub_le _ _).trans (by linarith [hM n,hv])
  have hG : (∑ i : Fin dim, ‖partialMap K.region.carrier i w.val‖^2)≤4*M^2 := by
    have H:=bulk_graph_norm_sq K.region.carrier w.val
    have H' := pow_le_pow_left₀ (norm_nonneg _) hw 2
    change ‖w.val‖^2≤(2*M)^2 at H'
    nlinarith [sq_nonneg ‖massMap K.region.carrier w.val‖]
  have HM : ‖massMap K.region.carrier w.val‖<ζ := by
    change ‖H1Mass K.region w‖<ζ
    dsimp [w]; rw [map_sub]
    exact hN n hn
  have HM2 : (A/δ)*‖massMap K.region.carrier w.val‖^2<η^2/4 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show A/δ≤C from by dsimp [C];linarith) (sq_nonneg _))
    rw [←hζeq]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ HM (norm_nonneg _) (by decide : (2:ℕ)≠0)) hC
  have HG : (B*δ)*(∑ i : Fin dim, ‖partialMap K.region.carrier i w.val‖^2)≤η^2/4 := by
    apply (mul_le_mul_of_nonneg_left hG (by positivity)).trans
    have H0 : B*M^2≤(B+1)*(M^2+1) := by nlinarith [sq_nonneg M]
    have H1 := mul_le_mul_of_nonneg_left H0 hδ.le
    nlinarith only [H1,hδ2]
  have H := HB w δ hδ hδ1
  rw [dist_eq_norm,←map_sub]
  change ‖H1Trace K w‖<η
  apply (sq_lt_sq₀ (norm_nonneg _) hη.le).mp
  nlinarith [H,HM2,HG,sq_nonneg η]

theorem H1Trace_compact (K : CenteredRegion dim) : EndoSequentialCompactLinear (E:=H1 K.region) (F:=TraceL2 K) (H1Trace K) := by
  intro u hu
  obtain ⟨M,hM⟩:=hu
  obtain ⟨v,φ,hφ,hv,hMass,hw⟩:=H1_physical_rellich K.region u M hM
  exact ⟨H1Trace K v,φ,hφ,H1_trace_strong_of_mass K (fun n=>u (φ n)) v M (fun n=>hM _) hv hMass⟩
#print axioms H1_trace_strong_of_mass
#print axioms H1Trace_compact
end RobinFull
