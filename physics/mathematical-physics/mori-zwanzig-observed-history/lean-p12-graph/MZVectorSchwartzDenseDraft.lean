import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open Filter Set MeasureTheory
open scoped ENNReal Topology SchwartzMap ContDiff
set_option maxHeartbeats 1400000
noncomputable section
namespace MZVectorLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
abbrev LineL2 (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure ℝ)

theorem schwartz_near_cc (f : ℝ→E) (hc : Continuous f) (hcf : HasCompactSupport f)
    (ε : ℝ) (hε : 0<ε) :
    ∃ g : 𝓢(ℝ,E), eLpNorm (f-(g : ℝ→E)) 2 (volume : Measure ℝ) ≤ ENNReal.ofReal ε := by
  obtain ⟨r,hr,hrs⟩ := hcf.isBounded.exists_pos_norm_le
  let φ : ContDiffBump (0:ℝ) := ⟨r,r+1,hr,by linarith⟩
  let S := Metric.closedBall (0:ℝ) (r+1)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hSfin : volume S ≠ (⊤:ℝ≥0∞) := ((isCompact_closedBall (0:ℝ) (r+1)).measure_lt_top (μ:=volume)).ne
  let A := ((volume S).toReal)^(1/(2:ℝ))
  have hA : 0≤A := by dsimp [A]; positivity
  let δ := ε/(1+A)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hu : UniformContinuous f := hc.uniformContinuous_of_tendsto_cocompact hcf.is_zero_at_infty
  obtain ⟨v,hvs,hva⟩ := hu.exists_contDiff_dist_le hδ
  let g : ℝ→E := fun x => φ x • v x
  have hgc : HasCompactSupport g := φ.hasCompactSupport.smul_right
  have hgs : ContDiff ℝ ∞ g := φ.contDiff.smul hvs
  refine ⟨hgc.toSchwartzMap hgs,?_⟩
  have hfcut (x : ℝ) : φ x • f x = f x := by
    by_cases hx : x∈tsupport f
    · have hxr : x∈Metric.closedBall (0:ℝ) r := by
        simpa using hrs x hx
      rw [φ.one_of_mem_closedBall hxr,one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]
  have hpt (x : ℝ) :
      ‖f x-g x‖ ≤ ‖(S.indicator (fun _ => (δ:ℂ))) x‖ := by
    by_cases hx : x∈S
    · rw [Set.indicator_of_mem hx,Complex.norm_real,Real.norm_of_nonneg hδ.le]
      unfold g
      nth_rw 1 [← hfcut x]
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg φ.nonneg]
      have hh : ‖f x-v x‖≤δ := by
        rw [norm_sub_rev,← dist_eq_norm]
        exact (hva x).le
      exact (mul_le_mul_of_nonneg_left hh φ.nonneg).trans (by nlinarith [φ.le_one (x:=x)])
    · have hxr : r+1 ≤ dist x 0 := le_of_lt (not_le.mp hx)
      have hz := φ.zero_of_le_dist hxr
      rw [Set.indicator_of_notMem hx,norm_zero]
      unfold g
      rw [hz,zero_smul,sub_zero,← hfcut x,hz,zero_smul,norm_zero]
  have hd : eLpNorm (f-g) 2 (volume : Measure ℝ) ≤
      eLpNorm (S.indicator (fun _ => (δ:ℂ))) 2 volume :=
    eLpNorm_mono_ae (Filter.Eventually.of_forall hpt)
  change eLpNorm (f-g) 2 _≤_
  refine hd.trans ?_
  rw [eLpNorm_indicator_const hS (by norm_num) (by simp),ENNReal.toReal_ofNat,
    ← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_of_nonneg hδ.le]
  have he : (volume S)^(1/(2:ℝ))=ENNReal.ofReal A := by
    unfold A
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hSfin]
  rw [he,← ENNReal.ofReal_mul hδ.le]
  apply ENNReal.ofReal_le_ofReal
  unfold δ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0<1+A)]
  nlinarith

theorem schwartz_toLp_dense : DenseRange (fun f : 𝓢(ℝ,E) => f.toLp 2 (volume : Measure ℝ)) := by
  intro f
  refine (mem_closure_iff_nhds_basis EMetric.nhds_basis_closed_eball).2 fun ε hε => ?_
  let δ := min (ε/2) 1
  have hδ : δ≠0 := by
    unfold δ
    have ha : 0<ε/2 := ENNReal.div_pos hε.ne' (by simp)
    exact (lt_min ha zero_lt_one).ne' 
  have hδtop : δ≠⊤ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have hδε : δ+δ≤ε := by
    calc
      _ ≤ ε/2+ε/2 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = _ := ENNReal.add_halves _
  obtain ⟨g,hg,he,hgc,hgLp⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by simp) hδ
  have Hd : 0<δ.toReal := ENNReal.toReal_pos hδ hδtop
  obtain ⟨k,hk⟩ := schwartz_near_cc g hgc hg δ.toReal Hd
  rw [ENNReal.ofReal_toReal hδtop] at hk
  refine ⟨k.toLp 2 volume, ⟨k,rfl⟩, ?_⟩
  rw [EMetric.mem_closedBall']
  have hfg : edist f (hgLp.toLp g)≤δ := by
    rw [← Lp.toLp_coeFn f (Lp.memLp f),Lp.edist_toLp_toLp]
    exact he
  have hgk : edist (hgLp.toLp g) (k.toLp 2 volume)≤δ := by
    rw [SchwartzMap.toLp,Lp.edist_toLp_toLp]
    exact hk
  exact (edist_triangle f (hgLp.toLp g) (k.toLp 2 volume)).trans ((add_le_add hfg hgk).trans hδε)

#print axioms schwartz_toLp_dense
end MZVectorLine
