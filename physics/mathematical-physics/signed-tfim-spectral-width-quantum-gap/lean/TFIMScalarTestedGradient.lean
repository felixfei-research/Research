import TFIMWittenVectorComponents
namespace SignedTFIM
open MeasureTheory
open scoped InnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

theorem gibbs_closedGraph_coordinateAdjoint_integral
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) (s : ℝ) (i : I)
    (φ : compactC1 (E := E)) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∀ z ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
        (testGradLp (μ := ν) b) s)).topologicalClosure,
      s * (∫ x, ((z.snd x) i) * φ.val x ∂ν) =
        ∫ x, z.fst x * adjD V (b i) φ.val x ∂ν := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  dsimp only
  intro z hz
  have H := gibbs_closedGraph_coordinateAdjoint μ b V hV s i φ z hz
  have h1 : ⟪testValueLp (μ := ν) φ,gradCoordLp ν i z.snd⟫_ℝ =
      ∫ x, ((z.snd x) i) * φ.val x ∂ν := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (σ := RingHom.id ℝ) (PiLp.proj 2 (fun _ : I => ℝ) i) z.snd,
      (compactContinuous_memLp (μ := ν) (embedCompactTest φ)).coeFn_toLp] with x hx hy
    change (gradCoordLp ν i z.snd) x = (z.snd x) i at hx
    change testValueLp (μ := ν) φ x = φ.val x at hy
    rw [hx,hy]
    rfl
  have h2 : ⟪compactContinuousLp (μ := ν) (formalAdjointTest V hV (b i) φ),z.fst⟫_ℝ =
      ∫ x, z.fst x * adjD V (b i) φ.val x ∂ν := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(compactContinuous_memLp (μ := ν) (formalAdjointTest V hV (b i) φ)).coeFn_toLp] with x hx
    change (compactContinuousLp (μ := ν) (formalAdjointTest V hV (b i) φ)) x =
      (formalAdjointTest V hV (b i) φ).val x at hx
    rw [hx]
    unfold adjD formalAdjointTest
    rw [real_inner_comm]
    change (φ.val x * dirD (b i) V x - dirD (b i) φ.val x)*z.fst x =
      z.fst x*(dirD (b i) V x*φ.val x-dirD (b i) φ.val x)
    ring
  rw [h1,h2] at H
  exact H

#print axioms gibbs_closedGraph_coordinateAdjoint_integral

theorem scalarLp_compactContinuous_inner_integral (ν : Measure E)
    [IsFiniteMeasureOnCompacts ν] (a : Lp ℝ 2 ν) (g : compactContinuous (E := E)) :
    ⟪a,compactContinuousLp (μ := ν) g⟫_ℝ = ∫ x, a x * g.val x ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(compactContinuous_memLp (μ := ν) g).coeFn_toLp] with x hx
  change compactContinuousLp (μ := ν) g x = g.val x at hx
  rw [hx,real_inner_comm]
  rfl

theorem gibbs_closedGraph_generator_resolvent_integral
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) (s : ℝ) (hs : s ≠ 0)
    (f : Lp ℝ 2 (gibbsMeasure μ V)) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    ∃ a : WithLp 2 (Lp ℝ 2 ν × Lp (EuclideanSpace ℝ I) 2 ν),
      a ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
        (testGradLp (μ := ν) b) s)).topologicalClosure ∧
      (∀ τ : compactC1 (E := E),
        s * ⟪a.fst,testValueLp (μ := ν) τ⟫_ℝ + ⟪a.snd,testGradLp (μ := ν) b τ⟫_ℝ =
          ⟪f,testValueLp (μ := ν) τ⟫_ℝ) ∧
      ∀ (ψ : E → ℝ), ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        s * (∫ x, a.fst x * ψ x ∂ν) +
          s⁻¹ * (∫ x, a.fst x * gibbsGenerator b V ψ x ∂ν) =
          ∫ x, f x * ψ x ∂ν := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  dsimp only
  obtain ⟨a,ha,hWeak,H⟩ := gibbs_closedGraph_generator_resolvent μ b V hV s hs f
  refine ⟨a,ha,hWeak,?_⟩
  intro ψ hψ hc
  have hh := H ψ hψ hc
  let c : compactC1 (E := E) := ⟨ψ,hψ.of_le (by norm_num),hc⟩
  change s * ⟪a.fst,compactContinuousLp (μ := ν) (embedCompactTest c)⟫_ℝ +
    s⁻¹ * ⟪a.fst,compactContinuousLp (μ := ν) (generatorTest b V ψ hV hψ hc)⟫_ℝ =
    ⟪f,compactContinuousLp (μ := ν) (embedCompactTest c)⟫_ℝ at hh
  rw [scalarLp_compactContinuous_inner_integral ν a.fst (embedCompactTest c),
    scalarLp_compactContinuous_inner_integral ν a.fst (generatorTest b V ψ hV hψ hc),
    scalarLp_compactContinuous_inner_integral ν f (embedCompactTest c)] at hh
  exact hh

#print axioms gibbs_closedGraph_generator_resolvent_integral

theorem adjD_const_mul (V g : E → ℝ) (c : ℝ) (v x : E) (hg : Differentiable ℝ g) :
    adjD V v (fun y => c * g y) x = c * adjD V v g x := by
  unfold adjD dirD
  rw [fderiv_const_mul (hg x), ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem scalarLp_compact_product_integrable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (a : Lp ℝ 2 μ) (g : E → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => a x * g x) μ := by
  exact (Lp.memLp a).integrable_mul (compactContinuous_memLp (μ := μ) ⟨g,hg,hc⟩)

theorem gibbsWitten_gradient_tested
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (V F : E → ℝ) (hV : ContDiff ℝ 3 V) (hF : ContDiff ℝ 1 F)
    (s : ℝ) (hs : s ≠ 0) (hSource : MemLp F 2 (gibbsMeasure μ V)) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V (hV.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num) :
      ContDiff ℝ 1 V).continuous (μ := μ)
    ∃ a : WithLp 2 (Lp ℝ 2 ν × Lp (EuclideanSpace ℝ I) 2 ν),
      a ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
        (testGradLp (μ := ν) b) s)).topologicalClosure ∧
      (∀ τ : compactC1 (E := E),
        s * ⟪a.fst,testValueLp (μ := ν) τ⟫_ℝ + ⟪a.snd,testGradLp (μ := ν) b τ⟫_ℝ =
          ⟪hSource.toLp F,testValueLp (μ := ν) τ⟫_ℝ) ∧
      ∀ i (φ : E → ℝ), ContDiff ℝ 3 φ → HasCompactSupport φ →
        (∫ x, (a.snd x) i * (gibbsGenerator b V φ x + s^2 * φ x) ∂ν) +
          (∑ j, ∫ x, (a.snd x) j * (dirD (b j) (dirD (b i) V) x * φ x) ∂ν) =
            ∫ x, dirD (b i) F x * φ x ∂ν := by
  let ν := gibbsMeasure μ V
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  letI := gibbsMeasure_compact V hV1.continuous (μ := μ)
  dsimp only
  obtain ⟨a,ha,hWeak,H⟩ := gibbs_closedGraph_generator_resolvent_integral μ b V hV1 s hs
    (hSource.toLp F)
  refine ⟨a,ha,hWeak,?_⟩
  intro i φ hφ hc
  let u := fun x => s⁻¹ * a.fst x
  let q := fun (j : I) x => (a.snd x) j
  let ψ := adjD V (b i) φ
  have hψ := adjD_compactC2 V φ (b i) hV hφ hc
  have hL := gibbsGenerator_compactC1 b V φ (hV.of_le (by norm_num)) hφ hc
  let G (j : I) := fun x => dirD (b j) (dirD (b i) V) x * φ x
  have hG (j : I) : ContDiff ℝ 1 (G j) ∧ HasCompactSupport (G j) :=
    ⟨(dirD_contDiff (b j) _ (dirD_contDiff (b i) _ hV (m := 2) (by norm_num))
        (m := 1) (by norm_num)).mul (hφ.of_le (by norm_num)), hc.mul_left⟩
  have aInt (g : E → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun x => a.fst x * g x) ν :=
    scalarLp_compact_product_integrable ν a.fst g hg hgc
  have hA (j : I) (T : E → ℝ) (hT : ContDiff ℝ 1 T) (hTc : HasCompactSupport T) :
      (∫ x, q j x * T x ∂ν) = ∫ x, u x * adjD V (b j) T x ∂ν := by
    have hh := gibbs_closedGraph_coordinateAdjoint_integral μ b V hV1 s j ⟨T,hT,hTc⟩ a ha
    change s * (∫ x, q j x * T x ∂ν) = ∫ x, a.fst x * adjD V (b j) T x ∂ν at hh
    simp only [u, mul_assoc, integral_const_mul]
    rw [← hh, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hS := H ψ hψ.1 hψ.2
  have hSourceEq : (∫ x, (hSource.toLp F) x * ψ x ∂ν) =
      ∫ x, F x * ψ x ∂ν := by
    apply integral_congr_ae
    filter_upwards [hSource.coeFn_toLp] with x hx
    rw [hx]
  rw [hSourceEq] at hS
  apply distributional_witten_coordinate b V φ u F (dirD (b i) F) q ν (s^2) i hV hφ
  · change (∫ x, u x * (gibbsGenerator b V ψ x + s^2 * ψ x) ∂ν) = _
    let hi := generatorTest b V ψ hV1 hψ.1 hψ.2
    simp only [u, mul_assoc, integral_const_mul]
    rw [show (fun x => a.fst x * (gibbsGenerator b V ψ x + s^2 * ψ x)) =
      (fun x => a.fst x * gibbsGenerator b V ψ x) +
        (fun x => s^2 * (a.fst x * ψ x)) by ext x; simp only [Pi.add_apply]; ring]
    have hGen : Integrable (fun x => a.fst x * gibbsGenerator b V ψ x) ν :=
      aInt _ hi.property.1 hi.property.2
    have hMultiple : Integrable (fun x => s^2 * (a.fst x * ψ x)) ν :=
      (aInt _ hψ.1.continuous hψ.2).const_mul (s^2)
    have hSum := integral_add hGen hMultiple
    change (∫ x, ((fun x => a.fst x * gibbsGenerator b V ψ x) +
        (fun x => s^2 * (a.fst x * ψ x))) x ∂ν) =
          (∫ x, a.fst x * gibbsGenerator b V ψ x ∂ν) +
          (∫ x, s^2 * (a.fst x * ψ x) ∂ν) at hSum
    rw [hSum, integral_const_mul]
    change _ = ∫ x, F x * ψ x ∂ν
    rw [← hS]
    field_simp
    all_goals ring
  · let T : E → ℝ := gibbsGenerator b V φ + (fun x => s^2 * φ x)
    have hT : ContDiff ℝ 1 T := hL.1.add (contDiff_const.mul (hφ.of_le (by norm_num)))
    have hTc : HasCompactSupport T := hL.2.add (hc.mul_left)
    have hh := hA i T hT hTc
    change (∫ x, q i x * T x ∂ν) = _
    rw [hh]
    apply integral_congr_ae
    filter_upwards with x
    unfold T
    rw [adjD_add _ _ _ (hL.1.differentiable (by norm_num))
      ((contDiff_const.mul (hφ.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num))).differentiable
        (by norm_num)), adjD_const_mul _ _ _ _ _ (hφ.differentiable (by norm_num))]
  · intro j
    exact hA j (G j) (hG j).1 (hG j).2
  · change (∫ x, dirD (b i) F x * φ x ∂gibbsMeasure μ V) =
      ∫ x, F x * adjD V (b i) φ x ∂gibbsMeasure μ V
    rw [gibbs_integral_eq μ V _ hV1.continuous, gibbs_integral_eq μ V _ hV1.continuous]
    convert gibbsWeighted_IBP_compact μ V φ F hV1 (hφ.of_le (by norm_num)) hF hc (b i) using 2
    · ext x; ring
    · ext x; unfold adjD; ring
  · let T : compactC1 (E := E) := ⟨gibbsGenerator b V φ,hL.1,hL.2⟩
    let P : compactC1 (E := E) := ⟨φ,hφ.of_le (by norm_num),hc⟩
    let aT := formalAdjointTest V hV1 (b i) T
    let aP := formalAdjointTest V hV1 (b i) P
    have hh := aInt (fun x => aT.val x + s^2 * aP.val x) (aT.property.1.add (continuous_const.mul aP.property.1))
      (aT.property.2.add aP.property.2.mul_left)
    convert hh.const_mul s⁻¹ using 1
    ext x
    dsimp [u,aT,aP,T,P,formalAdjointTest,adjD]
    ring
  · intro j
    let T : compactC1 (E := E) := ⟨G j,(hG j).1,(hG j).2⟩
    let aT := formalAdjointTest V hV1 (b j) T
    have hh := aInt _ aT.property.1 aT.property.2
    convert hh.const_mul s⁻¹ using 1
    ext x
    dsimp [u,aT,T,G,formalAdjointTest,adjD]
    ring

#print axioms gibbsWitten_gradient_tested
end SignedTFIM
