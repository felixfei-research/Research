import OseenActualL2Core
import IwaniecActualCompactSmoothApprox
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OseenStability

theorem actual_compactSmooth_L2_approx_continuous (f:V→ℝ)
    (hf:Continuous f) (hK:HasCompactSupport f) (hmem:L2mem f) (ε:ℝ) (hε:0<ε) :
    ∃ g:V→ℝ,∃ hg:L2mem g,ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ‖asL2 f hmem-asL2 g hg‖≤ε := by
  obtain ⟨R,hR,h⟩:=IwaniecMartin.actual_compact_smooth_uniform_approx f hf hK
  let K:=closedBall (0:V) R
  let C:ℝ≥0∞:=(volume K)^(1/(2:ℝ))
  have hC:C≠⊤:=by
    dsimp [C,K];exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (isCompact_closedBall _ _).measure_lt_top.ne
  let δ:=ε/(C.toReal+1)
  have hδ:0<δ:=div_pos hε (by positivity)
  obtain ⟨g,hg,hgc,herr,hout⟩:=h δ hδ
  have hgm:=mem_l2_cont_compact g hg.continuous hgc
  refine ⟨g,hgm,hg,hgc,?_⟩
  have he:eLpNorm (f-g) 2 volume ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ eLpNorm (K.indicator fun _=>δ) 2 volume := by
        apply eLpNorm_mono_real
        intro x
        by_cases hx:x∈K
        · rw [indicator_of_mem hx];exact herr x
        · rw [indicator_of_notMem hx]
          obtain ⟨hf0,hg0⟩:=hout x hx
          simp [hf0,hg0]
      _ = ENNReal.ofReal δ*C := by
        rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet (by norm_num) (by simp)]
        simp only [C,enorm_eq_nnnorm,Real.nnnorm_of_nonneg hδ.le,ENNReal.ofReal_eq_coe_nnreal hδ.le]
        rfl
      _ ≤ ENNReal.ofReal ε := by
        rw [←ENNReal.ofReal_toReal hC,←ENNReal.ofReal_mul hδ.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp [δ];rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [ENNReal.toReal_nonneg (a:=C)]
  unfold asL2
  rw [←MemLp.toLp_sub hmem hgm,Lp.norm_toLp]
  exact (ENNReal.toReal_mono (by simp) he).trans_eq (ENNReal.toReal_ofReal hε.le)

theorem actual_smooth_L2_dense (u:L2) (ε:ℝ) (hε:0<ε) :
    ∃ g:V→ℝ,∃ hg:L2mem g,ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ‖u-asL2 g hg‖<ε := by
  have hu:=Lp.memLp u
  obtain ⟨f,hfc,hferr,hfcont,hfl⟩:=hu.exists_hasCompactSupport_eLpNorm_sub_le (by simp) (ε:=ENNReal.ofReal (ε/3)) (by simp [hε])
  have hf0:asL2 (fun x=>u x) hu=u:=by
    apply Lp.ext;exact hu.coeFn_toLp
  have huf:‖u-asL2 f hfl‖≤ε/3:=by
    rw [←hf0]
    unfold asL2
    rw [←MemLp.toLp_sub hu hfl,Lp.norm_toLp]
    exact (ENNReal.toReal_mono (by simp) hferr).trans_eq (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨g,hg,hgs,hgc,hfg⟩:=actual_compactSmooth_L2_approx_continuous f hfcont hfc hfl (ε/3) (by positivity)
  refine ⟨g,hg,hgs,hgc,?_⟩
  calc
    _ = ‖(u-asL2 f hfl)+(asL2 f hfl-asL2 g hg)‖ := by congr 1;abel
    _ ≤ ‖u-asL2 f hfl‖+‖asL2 f hfl-asL2 g hg‖ := norm_add_le _ _
    _ < ε := by linarith

#print axioms actual_smooth_L2_dense
end OseenStability
