import WassersteinStrictStream
import WassersteinCostDerivative

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology ContDiff
noncomputable section
namespace HermiteGap

theorem physical_score_integral (p : ℝ) (f g : ℝ→ℝ)
    (hf : Continuous f) (hg : Continuous g) (hdf : Continuous (deriv f))
    (hdg : Continuous (deriv g)) :
    (∫ z, affineCostD p (hermiteScalar z.1) (hermiteScalar z.2) (jetPhysX f g z)
        (jetPhysY f g z) 0 ∂gaussian2) =
      p * ∫ z, streamScore p f g z ∂uniform2 := by
  rw [←unCoordinate_pushforward]
  have meas : Measurable (fun z : ℝ×ℝ =>
    affineCostD p (hermiteScalar z.1) (hermiteScalar z.2) (jetPhysX f g z) (jetPhysY f g z) 0) := by
    have := gaussianCDF_meas
    have := (gauss_pdf_cont 1).measurable
    unfold affineCostD jetPhysX jetPhysY hermiteScalar
    fun_prop
  rw [integral_map unCoordinate_meas.aemeasurable meas.aestronglyMeasurable,←integral_const_mul]
  apply integral_congr_ae
  have hAE : ∀ᵐ z ∂uniform2, z ∈ interiorSquare := by
    unfold uniform2 unif01 interiorSquare
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hAE] with z hz
  have hx := gaussInverse_right hz.1
  have hy := gaussInverse_right hz.2
  unfold affineCostD jetPhysX jetPhysY unCoordinate streamScore pulledCovectorX pulledCovectorY costCovectorX costCovectorY normQ
  dsimp only
  rw [hx,hy]
  simp only [zero_mul,add_zero]
  have hpow : p/2-1 = (p-2)/2 := by ring
  rw [hpow]
  ring

theorem jetPhys_continuous (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hdf : Continuous (deriv f)) (hdg : Continuous (deriv g)) :
    Continuous (jetPhysX f g) ∧ Continuous (jetPhysY f g) := by
  have hC : Continuous gaussianCDF := continuous_iff_continuousAt.mpr fun x =>
    (gauss_cdf_deriv 1 (by norm_num) x).continuousAt
  have hX := hC.comp (continuous_fst : Continuous (Prod.fst : ℝ×ℝ→ℝ))
  have hY := hC.comp (continuous_snd : Continuous (Prod.snd : ℝ×ℝ→ℝ))
  exact ⟨(((hdf.comp hY).mul (hg.comp hX)).neg).div
      ((gauss_pdf_cont 1).comp continuous_fst) (fun _ => (gaussianPDFReal_pos _ _ _ (by norm_num)).ne'),
    ((hdg.comp hX).mul (hf.comp hY)).div
      ((gauss_pdf_cont 1).comp continuous_snd) (fun _ => (gaussianPDFReal_pos _ _ _ (by norm_num)).ne')⟩

theorem compact_jet_bounds (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hdf : Continuous (deriv f)) (hdg : Continuous (deriv g))
    (a b c d : ℝ) (ha : a∈Ioo 0 1) (hb : b∈Ioo 0 1)
    (hc : c∈Ioo 0 1) (hd : d∈Ioo 0 1)
    (hf0 : ∀ y∉Icc c d, f y=0 ∧ deriv f y=0)
    (hg0 : ∀ x∉Icc a b, g x=0 ∧ deriv g x=0) :
    ∃ M≥0, ∀ z : ℝ×ℝ, (jetPhysX f g z=0 ∧ jetPhysY f g z=0) ∨
      (|hermiteScalar z.1|≤M ∧ |hermiteScalar z.2|≤M ∧ |jetPhysX f g z|≤M ∧ |jetPhysY f g z|≤M) := by
  let K := Icc (gaussInverse a) (gaussInverse b) ×ˢ Icc (gaussInverse c) (gaussInverse d)
  have Kc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hHs : Continuous hermiteScalar := by unfold hermiteScalar; fun_prop
  obtain ⟨M1,h1⟩ := Kc.exists_bound_of_continuousOn (hHs.comp continuous_fst).continuousOn
  obtain ⟨M2,h2⟩ := Kc.exists_bound_of_continuousOn (hHs.comp continuous_snd).continuousOn
  obtain ⟨M3,h3⟩ := Kc.exists_bound_of_continuousOn (jetPhys_continuous f g hf hg hdf hdg).1.continuousOn
  obtain ⟨M4,h4⟩ := Kc.exists_bound_of_continuousOn (jetPhys_continuous f g hf hg hdf hdg).2.continuousOn
  let M := max 0 (max (max M1 M2) (max M3 M4))
  refine ⟨M,le_max_left _ _, fun z => ?_⟩
  by_cases hz : z∈K
  · right
    simp only [Real.norm_eq_abs] at h1 h2 h3 h4
    exact ⟨(h1 _ hz).trans (by dsimp [M]; simp), (h2 _ hz).trans (by dsimp [M]; simp),
      (h3 _ hz).trans (by dsimp [M]; simp), (h4 _ hz).trans (by dsimp [M]; simp)⟩
  left
  have hcoord : ¬ (gaussianCDF z.1 ∈ Icc a b ∧ gaussianCDF z.2 ∈ Icc c d) := by
    intro H
    apply hz
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact gaussianCDF_strictMono.le_iff_le.mp (by rw [gaussInverse_right ha]; exact H.1.1)
    · exact gaussianCDF_strictMono.le_iff_le.mp (by rw [gaussInverse_right hb]; exact H.1.2)
    · exact gaussianCDF_strictMono.le_iff_le.mp (by rw [gaussInverse_right hc]; exact H.2.1)
    · exact gaussianCDF_strictMono.le_iff_le.mp (by rw [gaussInverse_right hd]; exact H.2.2)
  by_cases hx : gaussianCDF z.1 ∈ Icc a b
  · obtain ⟨H,H'⟩ := hf0 _ (fun h => hcoord ⟨hx,h⟩)
    simp [jetPhysX,jetPhysY,H,H']
  · obtain ⟨H,H'⟩ := hg0 _ hx
    simp [jetPhysX,jetPhysY,H,H']

/-- The compact, Gaussian-measure-preserving perturbation has strictly negative first cost
variation for every real p>2. -/
theorem strict_gaussian_cost_variation (p : ℝ) (hp : 2<p)
    (hI : Integrable (fun z : ℝ×ℝ => (normQ z.1 z.2)^(p/2)) gaussian2) :
    ∃ (r : ℝ) (hr : 0<r), ∃ δ>0, δ<1/2 ∧
      let f : ℝ→ℝ := localBump localY r hr
      let g : ℝ→ℝ := localBump localX r hr
      (∀ y∉Ioo δ (1-δ), f y=0 ∧ deriv f y=0) ∧
      (∀ x∉Ioo δ (1-δ), g x=0 ∧ deriv g x=0) ∧
      ∃ b>0, (∫ z, affineCost p (hermiteScalar z.1) (hermiteScalar z.2)
          (jetPhysX f g z) (jetPhysY f g z) b ∂gaussian2) <
        ∫ z, (normQ z.1 z.2)^(p/2) ∂gaussian2 := by
  obtain ⟨r,hr,δ,hδ,hδ',hbox,hpbox⟩ := positive_curl_box p hp
  let F := localBump localY r hr
  let G := localBump localX r hr
  let f : ℝ→ℝ := F
  let g : ℝ→ℝ := G
  have hCX : localX ∈ Icc (localX-r) (localX+r) := ⟨by linarith,by linarith⟩
  have hCY : localY ∈ Icc (localY-r) (localY+r) := ⟨by linarith,by linarith⟩
  have ux {u} (hu : u∈Icc (localX-r) (localX+r)) : u∈Ioo δ (1-δ) := (hbox (show (u,localY)∈_ from ⟨hu,hCY⟩)).1
  have vy {v} (hv : v∈Icc (localY-r) (localY+r)) : v∈Ioo δ (1-δ) := (hbox (show (localX,v)∈_ from ⟨hCX,hv⟩)).2
  have I {u : ℝ} (hu : u∈Ioo δ (1-δ)) : u∈Ioo (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hfC : Continuous f := (F.contDiff : ContDiff ℝ 1 f).continuous
  have hgC : Continuous g := (G.contDiff : ContDiff ℝ 1 g).continuous
  have hfD : Continuous (deriv f) := bump_continuousDeriv F
  have hgD : Continuous (deriv g) := bump_continuousDeriv G
  have F0 (y) (hy : y∉Ioo (localY-r) (localY+r)) : f y=0 ∧ deriv f y=0 :=
    ⟨bump_zero_outside _ _ _ hy,bump_deriv_zero_outside _ _ _ hy⟩
  have G0 (x) (hx : x∉Ioo (localX-r) (localX+r)) : g x=0 ∧ deriv g x=0 :=
    ⟨bump_zero_outside _ _ _ hx,bump_deriv_zero_outside _ _ _ hx⟩
  obtain ⟨M,hM,HB⟩ := compact_jet_bounds f g hfC hgC hfD hgD _ _ _ _
    (I (ux ⟨le_rfl,by linarith⟩)) (I (ux ⟨by linarith,le_rfl⟩))
    (I (vy ⟨le_rfl,by linarith⟩)) (I (vy ⟨by linarith,le_rfl⟩))
    (fun v hv => F0 v (fun H => hv ⟨H.1.le,H.2.le⟩))
    (fun u hu => G0 u (fun H => hu ⟨H.1.le,H.2.le⟩))
  have K := jetPhys_continuous f g hfC hgC hfD hgD
  have hDer := integrated_affineCost gaussian2 p hp (fun z => hermiteScalar z.1)
    (fun z => hermiteScalar z.2) (jetPhysX f g) (jetPhysY f g)
    (by unfold hermiteScalar; fun_prop) (by unfold hermiteScalar; fun_prop)
    K.1.measurable K.2.measurable
    (by simpa [affineCost,normQ] using hI) M hM HB
  have hn := physical_score_integral p f g hfC hgC hfD hgD
  have hpos := strict_score_on_box p r δ hr hδ hbox hpbox
  have hneg : (∫ z, affineCostD p (hermiteScalar z.1) (hermiteScalar z.2)
      (jetPhysX f g z) (jetPhysY f g z) 0 ∂gaussian2) < 0 := by
    rw [hn]
    exact mul_neg_of_pos_of_neg (by linarith) hpos
  obtain ⟨b,hb,HS⟩ := positive_decrease_of_negative_deriv hDer hneg
  refine ⟨r,hr,δ,hδ,hδ', fun y hy => F0 y (fun H => hy (vy ⟨H.1.le,H.2.le⟩)),
    fun x hx => G0 x (fun H => hx (ux ⟨H.1.le,H.2.le⟩)),b,hb,?_⟩
  simpa [affineCost,normQ] using HS

end HermiteGap
