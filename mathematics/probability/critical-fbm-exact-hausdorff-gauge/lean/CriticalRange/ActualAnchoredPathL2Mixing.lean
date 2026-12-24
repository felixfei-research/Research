import CriticalRange.ActualAnchoredPathRealCylinderMixing
import CriticalRange.ActualUniformDenseBilinearTransfer

/-! Arbitrary square-integrable observables of the original stationary
anchored compact path decorrelate. The literal shared path law gives
isometric pullbacks to the sample space; centered correlation is a
uniformly bounded bilinear form, extended from the actual dense real
Fourier cylinders. No path mixing or approximation hypothesis. -/

open Bornology Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace CriticalRange
noncomputable section

variable {Ω T V : Type} [MeasurableSpace Ω] [MetricSpace T]
variable [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V]
variable [CompactSpace T] [SecondCountableTopology T] {d : ℕ}
variable [MeasurableSpace C(T,EuclideanSpace ℝ (Fin d))]
variable [BorelSpace C(T,EuclideanSpace ℝ (Fin d))]

/-- True mixing of arbitrary real L² observables on the actual compact
anchored fBM path, with integrability against its unmodified law. -/
theorem literal_fbm_anchored_compact_path_l2_mixing
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v)))
    (H : ℝ) (hH0 : 0<H) (hH1 : H<1) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (t : T → V) (ht : Continuous t) (b : V)
    (g h : C(T,EuclideanSpace ℝ (Fin d)) → ℝ)
    (hg : MemLp g 2 (P.map (literalFBMAnchoredCompactPath x t b)))
    (hh : MemLp h 2 (P.map (literalFBMAnchoredCompactPath x t b))) :
    Tendsto (fun k : V => ∫ ω, g (literalFBMAnchoredCompactPath x t b ω) *
      h (literalFBMAnchoredCompactPath x t (b+k) ω) ∂P) (cobounded V)
      (𝓝 ((∫ ω, g (literalFBMAnchoredCompactPath x t b ω) ∂P) *
        (∫ ω, h (literalFBMAnchoredCompactPath x t b ω) ∂P))) := by
  let F (c : V) : Ω → C(T,EuclideanSpace ℝ (Fin d)) := literalFBMAnchoredCompactPath x t c
  have hF (c : V) : AEMeasurable (F c) P :=
    literal_fbm_anchored_compact_path_aemeasurable P x hx hcx t ht c
  let ν : Measure C(T,EuclideanSpace ℝ (Fin d)) := P.map (F b)
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hF b)
  have hLaw (c : V) : P.map (F c) = ν :=
    literal_fbm_anchored_compact_path_law_stationary P x hx hcx H hH0 law t ht c b
  let Fm (c : V) : Ω → C(T,EuclideanSpace ℝ (Fin d)) := (hF c).mk (F c)
  have hFm (c : V) : F c =ᵐ[P] Fm c := (hF c).ae_eq_mk
  have hPres (c : V) : MeasurePreserving (Fm c) P ν :=
    ⟨(hF c).measurable_mk,(Measure.map_congr (hFm c).symm).trans (hLaw c)⟩
  let U (c : V) : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 P :=
    Lp.compMeasurePreservingₗᵢ ℝ (Fm c) (hPres c)
  have hU (c : V) (f : Lp ℝ 2 ν) : U c f =ᵐ[P] (f ∘ F c) :=
    (Lp.coeFn_compMeasurePreserving f (hPres c)).trans ((hFm c).symm.fun_comp (f : C(T,EuclideanSpace ℝ (Fin d)) → ℝ))
  have hOne : MemLp (fun _ : C(T,EuclideanSpace ℝ (Fin d)) => (1 : ℝ)) 2 ν := memLp_const 1
  let one := hOne.toLp (fun _ : C(T,EuclideanSpace ℝ (Fin d)) => (1:ℝ))
  let mean (f : Lp ℝ 2 ν) : ℝ := ⟪one,f⟫_ℝ
  have hMean (f : Lp ℝ 2 ν) : mean f = ∫ ω, f (F b ω) ∂P := by
    calc
      _ = ∫ y, f y ∂ν := by
        change ⟪one,f⟫_ℝ = _
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hOne.coeFn_toLp] with y hy
        change one y = 1 at hy
        change ⟪one y,f y⟫_ℝ = f y
        rw [hy]
        simp
      _ = _ := integral_map (hF b) (Lp.aestronglyMeasurable f)
  have hJoin (k : V) (f j : Lp ℝ 2 ν) : ⟪U b f,U (b+k) j⟫_ℝ =
      ∫ ω, f (F b ω) * j (F (b+k) ω) ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hU b f,hU (b+k) j] with ω hω hω'
    change ⟪U b f ω,U (b+k) j ω⟫_ℝ = f (F b ω)*j (F (b+k) ω)
    change U b f ω = f (F b ω) at hω
    change U (b+k) j ω = j (F (b+k) ω) at hω'
    rw [hω,hω']
    simp [mul_comm]
  let A (k : V) (f j : Lp ℝ 2 ν) : ℝ := ⟪U b f,U (b+k) j⟫_ℝ - mean f*mean j
  let B (k : V) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (A k)
      (fun f f' j => by
        have hpair : ⟪U b (f+f'),U (b+k) j⟫_ℝ =
            ⟪U b f,U (b+k) j⟫_ℝ + ⟪U b f',U (b+k) j⟫_ℝ := by
          rw [(U b).map_add]
          exact inner_add_left (U b f) (U b f') (U (b+k) j)
        have hm : mean (f+f') = mean f + mean f' := inner_add_right one f f'
        unfold A
        rw [hpair,hm]
        ring)
      (fun c f j => by dsimp only [A,mean]; simp only [map_smul,real_inner_smul_left,
        real_inner_smul_right,smul_eq_mul]; ring)
      (fun f j j' => by
        have hpair : ⟪U b f,U (b+k) (j+j')⟫_ℝ =
            ⟪U b f,U (b+k) j⟫_ℝ + ⟪U b f,U (b+k) j'⟫_ℝ := by
          rw [(U (b+k)).map_add]
          exact inner_add_right (U b f) (U (b+k) j) (U (b+k) j')
        have hm : mean (j+j') = mean j + mean j' := inner_add_right one j j'
        unfold A
        rw [hpair,hm]
        ring)
      (fun c f j => by dsimp only [A,mean]; simp only [map_smul,real_inner_smul_right,smul_eq_mul]; ring)
  let K : ℝ := 1+‖one‖^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hBound (k : V) (f j : Lp ℝ 2 ν) : ‖B k f j‖ ≤ K*‖f‖*‖j‖ := by
    change ‖⟪U b f,U (b+k) j⟫_ℝ - mean f*mean j‖ ≤ K*‖f‖*‖j‖
    have hu : ‖⟪U b f,U (b+k) j⟫_ℝ‖ ≤ ‖f‖*‖j‖ := by
      simpa only [(U b).norm_map,(U (b+k)).norm_map] using norm_inner_le_norm (𝕜:=ℝ) (U b f) (U (b+k) j)
    have hm (z : Lp ℝ 2 ν) : ‖mean z‖ ≤ ‖one‖*‖z‖ := norm_inner_le_norm (𝕜:=ℝ) one z
    have hmul : ‖mean f*mean j‖ ≤ (‖one‖*‖f‖)*(‖one‖*‖j‖) := by
      rw [norm_mul]
      exact mul_le_mul (hm f) (hm j) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc
      _ ≤ ‖⟪U b f,U (b+k) j⟫_ℝ‖ + ‖mean f*mean j‖ := norm_sub_le _ _
      _ ≤ ‖f‖*‖j‖+(‖one‖*‖f‖)*(‖one‖*‖j‖) := add_le_add hu hmul
      _ = _ := by dsimp only [K]; ring
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense T
  let S : Set (Lp ℝ 2 ν) := Set.range (fun a : Σ I : Finset D,
    ((I → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) × Bool =>
      densePathRealFourierLp ν D a.1 a.2.1 a.2.2)
  have hD : Dense ((Submodule.span ℝ S : Submodule ℝ (Lp ℝ 2 ν)) : Set (Lp ℝ 2 ν)) :=
    dense_path_real_fourier_lp_span ν D hDc hDd
  have hCorr (k : V) (f j : Lp ℝ 2 ν) : B k f j =
      (∫ ω, f (F b ω)*j (F (b+k) ω) ∂P) -
        ((∫ ω, f (F b ω) ∂P)*(∫ ω, j (F b ω) ∂P)) := by
    change A k f j = _
    simp only [A,hMean,hJoin]
  have hClass (c : V) (I : Finset D) (L : (I → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (r : Bool) :
      (fun ω => densePathRealFourierLp ν D I L r (F c ω)) =ᵐ[P]
        (fun ω => densePathRealFourierPart D I L r (F c ω)) := by
    have hc : (densePathRealFourierLp ν D I L r : C(T,EuclideanSpace ℝ (Fin d)) → ℝ) =ᵐ[P.map (F c)]
        densePathRealFourierPart D I L r := by
      rw [hLaw]
      exact densePathRealFourierLp_ae_eq ν D I L r
    exact ae_eq_comp (hF c) hc
  have hGen : ∀ f ∈ S, ∀ j ∈ S, Tendsto (fun k => B k f j) (cobounded V) (𝓝 0) := by
    intro f hf j hj
    obtain ⟨⟨I,L,r⟩,rfl⟩ := hf
    obtain ⟨⟨J,R,s⟩,rfl⟩ := hj
    let f0 := densePathRealFourierLp ν D I L r
    let j0 := densePathRealFourierLp ν D J R s
    have hEq (k : V) : B k f0 j0 =
        (∫ ω, densePathRealFourierPart D I L r (F b ω) *
          densePathRealFourierPart D J R s (F (b+k) ω) ∂P) -
        ((∫ ω, densePathRealFourierPart D I L r (F b ω) ∂P) *
         (∫ ω, densePathRealFourierPart D J R s (F b ω) ∂P)) := by
      rw [hCorr]
      have hMul : (∫ ω, f0 (F b ω)*j0 (F (b+k) ω) ∂P) =
          ∫ ω, densePathRealFourierPart D I L r (F b ω) *
            densePathRealFourierPart D J R s (F (b+k) ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hClass b I L r,hClass (b+k) J R s] with ω hω hω'
        exact congrArg₂ (· * ·) hω hω'
      rw [hMul,integral_congr_ae (hClass b I L r),integral_congr_ae (hClass b J R s)]
    have hlim := literal_fbm_anchored_compact_path_real_cylinder_mixing P x hx hcx H hH1 law t ht b D I J L R r s
    change Tendsto (fun k => B k f0 j0) (cobounded V) (𝓝 0)
    simp_rw [hEq]
    have hlim₀ := hlim.sub (tendsto_const_nhds
      (x:=((∫ ω, densePathRealFourierPart D I L r (F b ω) ∂P) *
        (∫ ω, densePathRealFourierPart D J R s (F b ω) ∂P))))
    simpa only [sub_self,F] using hlim₀
  let f0 := hg.toLp g
  let j0 := hh.toLp h
  have hLimit := tendsto_uniform_bilinear_of_spanning (cobounded V) S S hD hD B K hK hBound hGen f0 j0
  have hFullG (c : V) : (fun ω => f0 (F c ω)) =ᵐ[P] (fun ω => g (F c ω)) := by
    have hfg : (f0 : C(T,EuclideanSpace ℝ (Fin d)) → ℝ) =ᵐ[P.map (F c)] g := by rw [hLaw]; exact hg.coeFn_toLp
    exact ae_eq_comp (hF c) hfg
  have hFullH (c : V) : (fun ω => j0 (F c ω)) =ᵐ[P] (fun ω => h (F c ω)) := by
    have hfh : (j0 : C(T,EuclideanSpace ℝ (Fin d)) → ℝ) =ᵐ[P.map (F c)] h := by rw [hLaw]; exact hh.coeFn_toLp
    exact ae_eq_comp (hF c) hfh
  let c₀ : ℝ := (∫ ω, g (F b ω) ∂P)*(∫ ω, h (F b ω) ∂P)
  have hEnd (k : V) : B k f0 j0 = (∫ ω, g (F b ω)*h (F (b+k) ω) ∂P)-c₀ := by
    rw [hCorr]
    dsimp only [c₀]
    have hMul : (∫ ω, f0 (F b ω)*j0 (F (b+k) ω) ∂P) =
        ∫ ω, g (F b ω)*h (F (b+k) ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hFullG b,hFullH (b+k)] with ω hω hω'
      exact congrArg₂ (· * ·) hω hω'
    rw [hMul,integral_congr_ae (hFullG b),integral_congr_ae (hFullH b)]
  simp_rw [hEnd] at hLimit
  have hLast := hLimit.add (tendsto_const_nhds (x:=c₀))
  simpa only [sub_add_cancel,zero_add,F,c₀] using hLast

end
end CriticalRange
