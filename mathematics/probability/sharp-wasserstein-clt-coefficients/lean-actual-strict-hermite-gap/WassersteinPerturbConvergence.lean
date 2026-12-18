import WassersteinActualCoupling

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

def perturbSize (β : ℝ) (n : ℕ) : ℝ := Real.sqrt (β*scale (n+1))

theorem perturbSize_pos (β : ℝ) (hβ : 0<β) (n : ℕ) : 0 < perturbSize β n :=
  Real.sqrt_pos.mpr (mul_pos hβ (scale_pos _ (by omega)))

theorem perturbSize_sq (β : ℝ) (hβ : 0≤β) (n : ℕ) : perturbSize β n ^ 2 = β*scale (n+1) :=
  Real.sq_sqrt (mul_nonneg hβ (scale_nn _))

theorem perturbSize_tendsto (β : ℝ) : Tendsto (perturbSize β) atTop (𝓝 0) := by
  have H := (scale_tendsto_zero.comp (tendsto_add_atTop_nat 1)).const_mul β
  simpa [perturbSize, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
    (show Tendsto (fun n => β*scale (n+1)) atTop (𝓝 (0:ℝ)) by simpa using H)

def physicalSequence (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (β : ℝ)
    (n : ℕ) : Plane→Plane :=
  physicalPerturbation f g hf.continuous.measurable hg.continuous.measurable (perturbSize β n)

theorem physicalSequence_drift_pointwise (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (β : ℝ) (hβ : 0<β) (z : Plane) :
    Tendsto (fun n => ((physicalSequence f g hf hg β n z).1-z.1) / scale (n+1))
      atTop (𝓝 (β*jetPhysX f g z)) ∧
    Tendsto (fun n => ((physicalSequence f g hf hg β n z).2-z.2) / scale (n+1))
      atTop (𝓝 (β*jetPhysY f g z)) := by
  have hN : Tendsto (perturbSize β) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨perturbSize_tendsto β, .of_forall fun n => (perturbSize_pos β hβ n).ne'⟩
  have h := physical_perturbation_first_variation f g hf hg z
  constructor
  · refine ((h.1.comp hN).const_mul β).congr ?_
    intro n
    change β*((((physicalSequence f g hf hg β n z).1-z.1)/perturbSize β n^2)) = _
    rw [perturbSize_sq β hβ.le]
    field_simp [(scale_pos (n+1) (Nat.succ_pos n)).ne',hβ.ne']
  · refine ((h.2.comp hN).const_mul β).congr ?_
    intro n
    change β*((((physicalSequence f g hf hg β n z).2-z.2)/perturbSize β n^2)) = _
    rw [perturbSize_sq β hβ.le]
    field_simp [(scale_pos (n+1) (Nat.succ_pos n)).ne',hβ.ne']

end HermiteGap

namespace HermiteGap
open Set Filter
open scoped ENNReal Topology

theorem physicalSequence_mem_future (M δ β : ℝ) (hδ : 0<δ) :
    ∀ᶠ n in atTop, |perturbSize β n| * M ≤ δ/2 := by
  have H := ((perturbSize_tendsto β).abs.mul_const M)
  have h : (0:ℝ) < δ/2 := by positivity
  exact (H.eventually (Iio_mem_nhds (show |(0:ℝ)| * M < δ/2 by simpa using h))).mono
    fun n hn => hn.le

theorem physicalSequence_meas (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (β : ℝ) (n : ℕ) : Measurable (physicalSequence f g hf hg β n) :=
  unCoordinate_meas.comp
    ((commutator f g hf.continuous.measurable hg.continuous.measurable (perturbSize β n)).measurable.comp coordinatePair_meas)

theorem critical_bnd_pointwise {F : ℕ→ℝ} {L B : ℝ}
    (hF : Tendsto F atTop (𝓝 L)) (hB : ∀ᶠ n in atTop, |F n|≤ B) : |L|≤B :=
  le_of_tendsto hF.abs hB

end HermiteGap

namespace HermiteGap
open Set Filter
open scoped ENNReal Topology

theorem sequence_drift_Lp (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Continuous (deriv f)) (hdg : Continuous (deriv g)) (β : ℝ) (hβ : 0<β)
    (p : ℝ≥0∞) (hp : 1≤p) (hpt : p≠∞)
    (B : ℝ) (hB : 0≤B) (hΔ : ∀ᶠ n in atTop, ∀ z : Plane,
      |(physicalSequence f g hf hg β n z).1-z.1| ≤ B*scale (n+1) ∧
      |(physicalSequence f g hf hg β n z).2-z.2| ≤ B*scale (n+1)) :
    Tendsto (fun n => eLpNorm (driftVelocity (physicalSequence f g hf hg β) n -
      fun z => E2mk (β*jetPhysX f g z) (β*jetPhysY f g z)) p gaussian2) atTop (𝓝 0) := by
  let T := physicalSequence f g hf hg β
  let X (n : ℕ) (z : Plane) := ((T n z).1-z.1)/scale (n+1)
  let Y (n : ℕ) (z : Plane) := ((T n z).2-z.2)/scale (n+1)
  have Jx : Measurable (jetPhysX f g) := by
    have := gaussianCDF_meas
    have := (gauss_pdf_cont 1).measurable
    have := hf.continuous.measurable
    have := hg.continuous.measurable
    have := hdf.measurable
    unfold jetPhysX
    fun_prop
  have Jy : Measurable (jetPhysY f g) := by
    have := gaussianCDF_meas
    have := (gauss_pdf_cont 1).measurable
    have := hf.continuous.measurable
    have := hg.continuous.measurable
    have := hdg.measurable
    unfold jetPhysY
    fun_prop
  have Xmeas (n : ℕ) : Measurable (X n) := by
    exact ((measurable_fst.comp (physicalSequence_meas f g hf hg β n)).sub measurable_fst).div_const _
  have Ymeas (n : ℕ) : Measurable (Y n) := by
    exact ((measurable_snd.comp (physicalSequence_meas f g hf hg β n)).sub measurable_snd).div_const _
  have h0 : p≠0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have C (Z : ℕ→Plane→ℝ) (J : Plane→ℝ) (hm : ∀ n, Measurable (Z n)) (hj : Measurable J)
      (hlim : ∀ z, Tendsto (fun n => Z n z) atTop (𝓝 (J z)))
      (hbd : ∀ᶠ n in atTop, ∀ z, |Z n z|≤B) :
      Tendsto (fun n => eLpNorm (Z n-J) p gaussian2) atTop (𝓝 0) := by
    refine eLpNorm_zero_of_eventually_bounded _ h0 hpt _ (2*B) (by positivity)
      (.of_forall fun n => (hm n).sub hj) (hbd.mono fun n hn z => ?_) ?_
    · exact (abs_sub _ _).trans (by linarith [hn z, critical_bnd_pointwise (hlim z) (hbd.mono fun n hn => hn z)])
    · intro z
      simpa using (hlim z).sub_const (J z)
  have absX : ∀ᶠ n in atTop, ∀ z, |X n z|≤B := hΔ.mono fun n hn z => by
    have H := scale_pos (n+1) (by omega)
    dsimp only [X]; rw [abs_div,abs_of_pos H,div_le_iff₀ H]
    exact (hn z).1
  have absY : ∀ᶠ n in atTop, ∀ z, |Y n z|≤B := hΔ.mono fun n hn z => by
    have H := scale_pos (n+1) (by omega)
    dsimp only [Y]; rw [abs_div,abs_of_pos H,div_le_iff₀ H]
    exact (hn z).2
  have hx := C X (fun z => β*jetPhysX f g z) Xmeas (measurable_const.mul Jx)
    (fun z => (physicalSequence_drift_pointwise f g hf hg β hβ z).1) absX
  have hy := C Y (fun z => β*jetPhysY f g z) Ymeas (measurable_const.mul Jy)
    (fun z => (physicalSequence_drift_pointwise f g hf hg β hβ z).2) absY
  have hxy := hx.add hy
  rw [zero_add] at hxy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hxy
    (.of_forall fun _ => zero_le _) (.of_forall fun n => ?_)
  have he : driftVelocity T n - (fun z => E2mk (β*jetPhysX f g z) (β*jetPhysY f g z)) =
      fun z => E2mk (X n z - β*jetPhysX f g z) (Y n z - β*jetPhysY f g z) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  rw [he]
  exact E2_pair_eLpNorm_le p hp
    (((Xmeas n).sub (measurable_const.mul Jx)).aestronglyMeasurable)
    (((Ymeas n).sub (measurable_const.mul Jy)).aestronglyMeasurable)

end HermiteGap

namespace HermiteGap
open Set Filter
open scoped ENNReal Topology

theorem physicalSequence_bounds (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (β δ M : ℝ) (hβ : 0<β) (hδ : 0<δ) (hδ' : δ<1) (L : ℝ≥0)
    (hfL : LipschitzWith L f) (hgL : LipschitzWith L g)
    (hfM : ∀ x, |f x|≤M) (hgM : ∀ x, |g x|≤M)
    (hfs : ∀ x∉Ioo δ (1-δ), f x=0) (hgs : ∀ x∉Ioo δ (1-δ), g x=0) :
    let T := physicalSequence f g hf hg β
    (∀ᶠ n in atTop, MeasurePreserving (T n) gaussian2 gaussian2) ∧
    (∃ B≥0, ∀ᶠ n in atTop, ∀ z : Plane,
      |(T n z).1-z.1|≤B*scale (n+1) ∧ |(T n z).2-z.2|≤B*scale (n+1)) ∧
    (∃ R≥0, ∀ᶠ n in atTop, ∀ z : Plane, (|z.1| > R ∨ |z.2| > R) → T n z=z) := by
  let T := physicalSequence f g hf hg β
  dsimp only
  have E := physicalSequence_mem_future M δ β hδ
  refine ⟨E.mono fun n ht => physicalPerturbation_preserves_gaussian f g _ _ _ δ M hδ ht hfM hgM hfs hgs, ?_, ?_⟩
  · obtain ⟨B,hB,H⟩ := physical_displacement_uniform f g hf.continuous.measurable hg.continuous.measurable
      δ M L hδ hδ' hfL hgL hfM hgM hfs hgs
    refine ⟨B*β,by positivity,E.mono fun n hn z => ?_⟩
    have b := H (perturbSize β n) hn z
    rw [perturbSize_sq β hβ.le] at b
    exact ⟨b.1.trans_eq (by ring),b.2.trans_eq (by ring)⟩
  · let x := gaussInverse (δ/2)
    let y := gaussInverse (1-δ/2)
    let R := max |x| |y|
    have Rx : gaussianCDF x=δ/2 := gaussInverse_right ⟨by positivity,by linarith⟩
    have Ry : gaussianCDF y=1-δ/2 := gaussInverse_right ⟨by linarith,by linarith⟩
    have KN (u : ℝ) (hu : gaussianCDF u∈Icc (δ/2) (1-δ/2)) : |u|≤R := by
      have hx : x≤u := gaussianCDF_strictMono.le_iff_le.mp (by rw [Rx]; exact hu.1)
      have hy : u≤y := gaussianCDF_strictMono.le_iff_le.mp (by rw [Ry]; exact hu.2)
      exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx),
        hy.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    refine ⟨R,(abs_nonneg x).trans (le_max_left _ _), E.mono fun n hn z hz => ?_⟩
    have hz' : gaussianCoordinatePair z ∉ Icc (δ/2) (1-δ/2) ×ˢ Icc (δ/2) (1-δ/2) := by
      intro H
      exact hz.elim (fun h => h.not_le (KN _ H.1)) (fun h => h.not_le (KN _ H.2))
    have E' := commutator_fixed_outside_inner f g hf.continuous.measurable hg.continuous.measurable
      (perturbSize β n) δ M hδ hn hfM hgM hfs hgs _ hz'
    change unCoordinate (commutator f g _ _ (perturbSize β n) (gaussianCoordinatePair z)) = z
    rw [E']
    exact unCoordinate_left z

end HermiteGap
