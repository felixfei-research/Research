import IwaniecActualCompactSmoothApprox
noncomputable section
open MeasureTheory Set Metric Filter Function
open scoped ContDiff SchwartzMap ENNReal Topology
namespace IwaniecMartin
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_compact_smooth_Lp_approx (f : V→E) (hf : Continuous f) (hK : HasCompactSupport f)
    (p : ℝ≥0∞) (hp0 : p≠0) (hpt : p≠⊤) (ε : ℝ) (hε : 0<ε) :
    ∃ g : 𝓢(V,E), HasCompactSupport g ∧ eLpNorm (f-(g : V→E)) p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨R,hR,h⟩ := actual_compact_smooth_uniform_approx f hf hK
  let K := closedBall (0:V) R
  let C := (volume K) ^ (1/p.toReal)
  have hC : C≠⊤ := by
    dsimp [C,K]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (isCompact_closedBall _ _).measure_lt_top.ne
  let δ := ε/(C.toReal+1)
  have hδ : 0<δ := div_pos hε (by positivity)
  obtain ⟨g,hg,hgK,herr,hout⟩ := h δ hδ
  let s : 𝓢(V,E) := hgK.toSchwartzMap hg
  refine ⟨s,hgK,?_⟩
  change eLpNorm (f-g) p volume ≤ ENNReal.ofReal ε
  calc
    _ ≤ eLpNorm (K.indicator fun _=>δ) p volume := by
      apply eLpNorm_mono_real
      intro x
      by_cases hx : x∈K
      · rw [indicator_of_mem hx]; exact herr x
      · rw [indicator_of_notMem hx]
        obtain ⟨hf0,hg0⟩ := hout x hx
        simp [hf0,hg0]
    _ = ENNReal.ofReal δ*C := by
      rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet hp0 hpt]
      simp only [C,enorm_eq_nnnorm,Real.nnnorm_of_nonneg hδ.le,ENNReal.ofReal_eq_coe_nnreal hδ.le]
      rfl
    _ ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal hC,← ENNReal.ofReal_mul hδ.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp [δ]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [ENNReal.toReal_nonneg (a:=C)]

theorem actual_schwartz_dense_Lp (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠⊤) :
    DenseRange (fun f : 𝓢(V,E) => f.toLp p (volume : Measure V)) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hp0 : p≠0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  obtain ⟨g,hgK,hgε,hgc,hgLp⟩ := (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le hp
    (ε := ENNReal.ofReal (ε/3)) (by simp [hε])
  obtain ⟨s,hsK,hsε⟩ := actual_compact_smooth_Lp_approx g hgc hgK p hp0 hp (ε/3) (by positivity)
  let z := hgLp.toLp g
  have hdist1 : dist x z≤ε/3 := by
    rw [Lp.dist_def]
    have hAE : (⇑x-⇑z)=ᵐ[volume] (⇑x-g) := Filter.EventuallyEq.rfl.sub hgLp.coeFn_toLp
    rw [eLpNorm_congr_ae hAE]
    have hh := ENNReal.toReal_mono (by simp) hgε
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  have hdist2 : dist z (s.toLp p volume)≤ε/3 := by
    rw [Lp.dist_def]
    have hAE : (⇑z-⇑(s.toLp p volume))=ᵐ[volume] (g-(s:V→E)) := hgLp.coeFn_toLp.sub (s.coeFn_toLp p volume)
    rw [eLpNorm_congr_ae hAE]
    have hh := ENNReal.toReal_mono (by simp) hsε
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  refine ⟨s.toLp p volume,⟨s,rfl⟩,?_⟩
  exact (dist_triangle x z _).trans_lt (by linarith)

#print axioms IwaniecMartin.actual_compact_smooth_Lp_approx
#print axioms IwaniecMartin.actual_schwartz_dense_Lp
end IwaniecMartin
