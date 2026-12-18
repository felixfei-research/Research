import TFIMScalarMassBound
import TFIMWeakConstant
namespace SignedTFIM
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
variable {E I T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [HasContDiffBump E]

set_option maxHeartbeats 800000 in
theorem gibbsResolvent_mass_zero_centered
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (b : I → E) (hb : Submodule.span ℝ (Set.range b) = ⊤) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    (l : Filter T) (s : T → ℝ) (hs : ∀ t, s t ≠ 0) (hs0 : Tendsto s l (𝓝 0))
    (f g : Lp ℝ 2 (gibbsMeasure μ V)) (hg : Integrable (fun x => g x) (gibbsMeasure μ V))
    (hg0 : (∫ x, g x ∂gibbsMeasure μ V) = 0) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∀ a : T → WithLp 2 (Lp ℝ 2 ν × Lp (EuclideanSpace ℝ I) 2 ν),
      (∀ t, a t ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
        (testGradLp (μ := ν) b) (s t))).topologicalClosure) →
      (∀ t (φ : compactC1 (E := E)),
        s t * ⟪(a t).fst,testValueLp (μ := ν) φ⟫_ℝ +
          ⟪(a t).snd,testGradLp (μ := ν) b φ⟫_ℝ = ⟪f,testValueLp (μ := ν) φ⟫_ℝ) →
      Tendsto (fun t => s t * ⟪(a t).fst,g⟫_ℝ) l (𝓝 0) := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  dsimp only
  intro a ha hWeak
  let r := fun t => s t • (a t).fst
  let q := fun t => s t • (a t).snd
  have hNorm (t : T) : ‖s t • a t‖ ≤ ‖f‖ :=
    massGraph_norm_bound (testValueLp (μ := ν)) (testGradLp (μ := ν) b)
      (s t) (hs t) f (a t) (ha t) (hWeak t)
  have hR (t : T) : ‖r t‖ ≤ ‖f‖ := (WithLp.norm_fst_le (Lp ℝ 2 ν) (s t • a t)).trans (hNorm t)
  have hQ (t : T) : ‖q t‖ ≤ ‖f‖ := (WithLp.norm_snd_le (Lp ℝ 2 ν) (s t • a t)).trans (hNorm t)
  have he (t : T) : s t * ⟪(a t).fst,g⟫_ℝ = ⟪r t,g⟫_ℝ := (real_inner_smul_left _ _ _).symm
  simp_rw [he]
  apply weakZero_normBounded_spanClosure l r ‖f‖ hR
    (Set.range (fun p : I × compactC1 (E := E) =>
      compactContinuousLp (μ := ν) (formalAdjointTest V hV (b p.1) p.2))) _ g
    (gibbsAdjointTestSpan_dense_centered μ b hb V hV g hg hg0)
  rintro _ ⟨⟨i,φ⟩,rfl⟩
  let Z := compactContinuousLp (μ := ν) (formalAdjointTest V hV (b i) φ)
  let U := testValueLp (μ := ν) φ
  let D := gradCoordLp ν i
  let C := ‖U‖* (‖D‖ * ‖f‖)
  change Tendsto (fun t => ⟪r t,Z⟫_ℝ) l (𝓝 0)
  have hId (t : T) : ⟪r t,Z⟫_ℝ = s t * ⟪U,D (q t)⟫_ℝ := by
    have H := gibbs_closedGraph_coordinateAdjoint μ b V hV (s t) i φ (a t) (ha t)
    change s t * ⟪U,D ((a t).snd)⟫_ℝ = ⟪Z,(a t).fst⟫_ℝ at H
    simp only [r,q,real_inner_smul_left,map_smul,real_inner_smul_right]
    rw [← real_inner_comm (a t).fst Z, ← H]
  have hsC : Tendsto (fun t => ‖s t‖ * C) l (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using hs0.norm.mul (tendsto_const_nhds (x := C))
  apply squeeze_zero_norm (fun t => ?_) hsC
  rw [hId,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖U‖*‖D (q t)‖ := norm_inner_le_norm _ _
    _ ≤ ‖U‖*(‖D‖*‖q t‖) := mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _)
    _ ≤ C := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ t) (norm_nonneg _)) (norm_nonneg _)

#print axioms gibbsResolvent_mass_zero_centered
end SignedTFIM
