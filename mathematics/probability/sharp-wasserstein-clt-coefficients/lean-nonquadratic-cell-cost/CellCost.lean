import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter Metric
open scoped Topology
noncomputable section
namespace WassersteinCell
def a (h : ℝ) := -(h/2)
def c (h : ℝ) := h/2
def V (h : ℝ) : Measure ℝ := volume.restrict (Ioc (a h) (c h))
def q (p b z : ℝ) := (z^2+b^2) ^ (p/2-1)
def m (p h b : ℝ) := (∫ z, q p b z ∂V h) / h
def g (p h b z : ℝ) := q p b z - m p h b
def y (p h b δ z : ℝ) := b - δ * g p h b z
def f (p h b δ z : ℝ) := (z^2 + (y p h b δ z)^2) ^ (p/2)
def D (p h b δ z : ℝ) :=
  (p/2) * (z^2+(y p h b δ z)^2)^(p/2-1) * (2 * y p h b δ z * (-g p h b z))

variable {p h b : ℝ}

lemma hab (hh : 0 < h) : a h ≤ c h := by unfold a c; linarith
lemma hql (hh : 0 < h) : a h < c h := by unfold a c; linarith
lemma qcont (hb : 0 < b) : Continuous (q p b) := by
  unfold q
  apply (by fun_prop : Continuous fun z : ℝ => z^2+b^2).rpow_const
  intro z
  left
  positivity
lemma gcont (hb : 0 < b) : Continuous (g p h b) :=
  (qcont hb).sub continuous_const
lemma ycont (hb : 0 < b) : Continuous (fun s : ℝ × ℝ => y p h b s.1 s.2) := by
  exact continuous_const.sub (continuous_fst.mul ((gcont hb).comp continuous_snd))

lemma intOn (_hh : 0 < h) {u : ℝ → ℝ} (hu : Continuous u) : Integrable u (V h) :=
  (hu.intervalIntegrable (a h) (c h)).1

lemma g_zero (hh : 0 < h) (hb : 0 < b) : ∫ z, g p h b z ∂V h = 0 := by
  unfold g
  rw [integral_sub (intOn hh (qcont hb)) (intOn hh continuous_const)]
  rw [MeasureTheory.integral_const]
  have hm : (V h).real univ = h := by
    simp [Measure.real, V, a, c, Real.volume_Ioc, show h/2 - -(h/2) = h by ring, hh.le]
  rw [hm, smul_eq_mul]
  unfold m
  field_simp; ring

lemma var_pos (hh : 0 < h) (hb : 0 < b) (hp : p ≠ 2) :
    0 < ∫ z, g p h b z ^ 2 ∂V h := by
  change 0 < ∫ z in Ioc (a h) (c h), g p h b z ^ 2
  rw [← intervalIntegral.integral_of_le (hab hh)]
  apply intervalIntegral.integral_pos (hql hh) ((gcont hb).pow 2).continuousOn
  · exact fun z _ => sq_nonneg _
  have hn : q p b 0 ≠ q p b (c h) := by
    intro e
    have e' := (Real.rpow_left_inj (by positivity : 0 ≤ (0 : ℝ)^2+b^2)
      (by positivity : 0 ≤ (c h)^2+b^2) (by intro hz; apply hp; linarith)).mp e
    have hc : 0 < c h := by unfold c; positivity
    nlinarith [sq_pos_of_pos hc]
  by_cases h0 : g p h b 0 = 0
  · refine ⟨c h, ⟨hab hh, le_rfl⟩, sq_pos_of_ne_zero ?_⟩
    intro hz
    apply hn
    unfold g at h0 hz
    linarith
  · exact ⟨0, ⟨by unfold a; linarith, by unfold c; linarith⟩, sq_pos_of_ne_zero h0⟩

lemma diff (_hb : 0 < b) (δ z : ℝ) (hx : z^2+(y p h b δ z)^2 ≠ 0) :
    HasDerivAt (fun t => f p h b t z) (D p h b δ z) δ := by
  have hy : HasDerivAt (fun t => y p h b t z) (-g p h b z) δ := by
    unfold y
    simpa using (hasDerivAt_const δ b).sub ((hasDerivAt_id δ).mul_const (g p h b z))
  convert ((hasDerivAt_const δ (z^2)).add (hy.pow 2)).rpow_const (Or.inl hx) using 1
  unfold D
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

lemma derivZero (hh : 0 < h) (hb : 0 < b) (hp : 1 < p) :
    HasDerivAt (fun δ => ∫ z, f p h b δ z ∂V h)
      (-p*b * (∫ z, g p h b z ^ 2 ∂V h)) 0 := by
  have hK : IsCompact (Icc (a h) (c h)) := isCompact_Icc
  obtain ⟨C, hC⟩ := (hK.bddAbove_image (gcont (p:=p) (h:=h) hb).norm.continuousOn)
  let ε := b / (2 * (|C| + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hy : ∀ δ ∈ Icc (-ε) ε, ∀ z ∈ Icc (a h) (c h), 0 < y p h b δ z := by
    intro δ hd z hz
    have hg : |g p h b z| ≤ C := hC ⟨z,hz,rfl⟩
    have hd' : |δ| ≤ ε := abs_le.mpr hd
    have ht : |δ * g p h b z| ≤ ε * (|C|+1) := by
      rw [abs_mul]
      exact mul_le_mul hd' (by linarith [le_abs_self C]) (abs_nonneg _) hε.le
    have he : ε * (|C|+1) = b/2 := by dsimp [ε]; field_simp
    unfold y
    linarith [le_abs_self (δ * g p h b z), ht.trans_eq he]
  have hz : ∀ᵐ z ∂V h, z ∈ Icc (a h) (c h) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx
  have hball : ∀ δ ∈ ball (0:ℝ) ε, δ ∈ Icc (-ε) ε := by
    intro δ hd
    simpa [Real.dist_eq, abs_le] using (le_of_lt (show |δ| < ε from by simpa [Real.dist_eq] using hd))
  have hbase : Continuous (fun s : ℝ × ℝ => s.2^2+(y p h b s.1 s.2)^2) :=
    (continuous_snd.pow 2).add ((ycont hb).pow 2)
  have hFcont : ∀ δ : ℝ, Continuous (f p h b δ) := by
    intro δ
    exact (hbase.comp (continuous_const.prodMk continuous_id)).rpow_const
      (fun _ => Or.inr (by linarith))
  let K := Icc (-ε) ε ×ˢ Icc (a h) (c h)
  have hdcont : ContinuousOn (fun s : ℝ × ℝ => D p h b s.1 s.2) K := by
    have hpw := hbase.continuousOn.rpow_const (s := K) (p := p/2-1)
      (fun s hs => Or.inl (by have := hy _ hs.1 _ hs.2; positivity))
    exact ((continuousOn_const.mul hpw).mul
      (((continuousOn_const.mul (ycont hb).continuousOn).mul
        (((gcont hb).comp continuous_snd).neg.continuousOn))))
  obtain ⟨B, hB⟩ := (((isCompact_Icc.prod hK) : IsCompact K).bddAbove_image hdcont.norm)
  have ha := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := V h) (F := f p h b) (F' := D p h b) (x₀ := (0:ℝ)) (bound := fun _ => B)
    hε (Eventually.of_forall fun δ => (hFcont δ).aestronglyMeasurable)
    (intOn hh (hFcont 0))
    (by
      have e : D p h b 0 = fun z => (p/2) * q p b z * (2*b*(-g p h b z)) := by
        funext z; simp [D, q, y]
      rw [e]
      exact (continuous_const.mul (qcont hb) |>.mul (continuous_const.mul (gcont hb).neg)).aestronglyMeasurable)
    (hz.mono fun z hz δ hd => hB ⟨(δ,z), ⟨hball δ hd,hz⟩, rfl⟩)
    (intOn hh continuous_const)
    (hz.mono fun z hz δ hd => diff hb δ z (by have := hy δ (hball δ hd) z hz; positivity))
  convert ha.2 using 1
  have e : D p h b 0 = fun z => (-p*b) * ((g p h b z)^2 + m p h b * g p h b z) := by
    funext z
    simp [D, y, g, q]
    ring
  rw [e, MeasureTheory.integral_const_mul, integral_add (intOn hh ((gcont hb).pow 2))
    (intOn hh (continuous_const.mul (gcont hb))), MeasureTheory.integral_const_mul, g_zero hh hb]
  ring
theorem improvement (hh : 0 < h) (hb : 0 < b) (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ δ > 0, (∫ z, f p h b δ z ∂V h) < ∫ z, f p h b 0 z ∂V h := by
  let F := fun δ => ∫ z, f p h b δ z ∂V h
  have hn : -p*b * (∫ z, g p h b z ^ 2 ∂V h) < 0 :=
    mul_neg_of_neg_of_pos (by have hpp : 0 < p := lt_trans zero_lt_one hp; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpp) hb)
      (var_pos hh hb hp2)
  have ht : Tendsto (slope F 0) (𝓝[>] (0:ℝ))
      (𝓝 (-p*b * (∫ z, g p h b z ^ 2 ∂V h))) :=
    (hasDerivAt_iff_tendsto_slope.mp (derivZero hh hb hp)).mono_left
      (nhdsWithin_mono _ (by intro x hx; simpa using (ne_of_gt hx : x ≠ 0)))
  have hs' : ∀ᶠ δ in 𝓝[>] (0:ℝ), slope F 0 δ < 0 := ht (Iio_mem_nhds hn)
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), slope F 0 δ < 0 ∧ 0 < δ :=
    Filter.Eventually.and hs' self_mem_nhdsWithin
  obtain ⟨δ, hs, hd⟩ := he.exists
  refine ⟨δ, hd, ?_⟩
  rw [slope_def_field, sub_zero] at hs
  exact sub_neg.mp (by simpa using (div_lt_iff₀ hd).mp hs)

open scoped ENNReal
def uniformCell (h : ℝ) : Measure ℝ := ENNReal.ofReal h⁻¹ • V h

lemma uniform_mass (hh : 0 < h) : (uniformCell h) univ = 1 := by
  simp [uniformCell, V, a, c, Real.volume_Ioc, show h / 2 - -(h / 2) = h by ring,
    ← ENNReal.ofReal_mul, hh.le, inv_mul_cancel₀ hh.ne']

lemma uniform_y (hh : 0 < h) (hb : 0 < b) (δ : ℝ) : ∫ z, y p h b δ z ∂uniformCell h = b := by
  rw [uniformCell, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  unfold y
  rw [integral_sub (intOn hh continuous_const) (intOn hh (continuous_const.mul (gcont hb))),
    MeasureTheory.integral_const_mul, g_zero hh hb, mul_zero, sub_zero, MeasureTheory.integral_const, smul_eq_mul]
  have hm : (V h).real univ = h := by
    simp [Measure.real, V, a, c, Real.volume_Ioc, show h/2 - -(h/2) = h by ring, hh.le]
  rw [hm]
  field_simp

lemma uniform_first (hh : 0 < h) : ∫ z, z ∂uniformCell h = 0 := by
  rw [uniformCell, MeasureTheory.integral_smul_measure]
  change (ENNReal.ofReal h⁻¹).toReal • (∫ z in Ioc (a h) (c h), z) = 0
  rw [← intervalIntegral.integral_of_le (hab hh), integral_id]
  simp [a, c]

def cellLaw (p h b δ : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (fun z => (z, y p h b δ z)) (uniformCell h)

def phase (h : ℝ) (w : ℝ × ℝ) : AddCircle h := (w.1 : AddCircle h)

def cost (p : ℝ) (w : ℝ × ℝ) : ℝ := (w.1^2+w.2^2)^(p/2)

lemma cellMapMeas (hb : 0 < b) (δ : ℝ) : Measurable (fun z => (z, y p h b δ z)) :=
  (continuous_id.prodMk ((ycont hb).comp (continuous_const.prodMk continuous_id))).measurable

theorem nonquadratic_cell_counterexample (hh : 0 < h) (hb : 0 < b) (hp : 1 < p)
    (hp2 : p ≠ 2) [Fact (0 < h)] :
    ∃ δ > 0,
      (cellLaw p h b δ) univ = 1 ∧
      (Measure.map (phase h) (cellLaw p h b δ) =
        ENNReal.ofReal h⁻¹ • (volume : Measure (AddCircle h))) ∧
      (∫ w, w.1 ∂cellLaw p h b δ) = 0 ∧
      (∫ w, w.2 ∂cellLaw p h b δ) = b ∧
      Integrable (cost p) (cellLaw p h b δ) ∧
      (∫ w, cost p w ∂cellLaw p h b δ) < ∫ w, cost p w ∂cellLaw p h b 0 := by
  obtain ⟨δ, hδ, hcost⟩ := improvement hh hb hp hp2
  have hco : Continuous (cost p) := by
    exact ((continuous_fst.pow 2).add (continuous_snd.pow 2)).rpow_const (fun _ => Or.inr (by linarith))
  have hcfn (t : ℝ) : Measurable (fun z : ℝ => (z, y p h b t z)) := cellMapMeas hb t
  have hcm : Measurable (fun z : ℝ => (z : AddCircle h)) :=
    (AddCircle.measurePreserving_mk h (a h)).measurable
  refine ⟨δ,hδ,?_,?_,?_,?_,?_,?_⟩
  · rw [cellLaw, Measure.map_apply (hcfn δ) MeasurableSet.univ, preimage_univ, uniform_mass hh]
  · unfold cellLaw
    change Measure.map ((fun z : ℝ => (z : AddCircle h)) ∘ Prod.fst)
      (Measure.map (fun z => (z, y p h b δ z)) (uniformCell h)) = _
    rw [Measure.map_map (hcm.comp measurable_fst) (hcfn δ)]
    change Measure.map (fun z : ℝ => (z : AddCircle h)) (uniformCell h) = _
    rw [uniformCell, Measure.map_smul]
    congr 1
    simpa only [V, show a h + h = c h by unfold a c; ring] using
      (AddCircle.measurePreserving_mk h (a h)).map_eq
  · rw [cellLaw, integral_map (hcfn δ).aemeasurable continuous_fst.aestronglyMeasurable]
    exact uniform_first hh
  · rw [cellLaw, integral_map (hcfn δ).aemeasurable continuous_snd.aestronglyMeasurable]
    exact uniform_y hh hb δ
  · have e : Continuous (f p h b δ) :=
      hco.comp (continuous_id.prodMk ((ycont hb).comp (continuous_const.prodMk continuous_id)))
    apply (integrable_map_measure hco.aestronglyMeasurable (hcfn δ).aemeasurable).2
    exact (intOn hh e).smul_measure ENNReal.ofReal_ne_top
  · simp only [cellLaw, integral_map (hcfn _).aemeasurable hco.aestronglyMeasurable]
    change (∫ z, f p h b δ z ∂uniformCell h) < ∫ z, f p h b 0 z ∂uniformCell h
    simp only [uniformCell, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ h⁻¹),
      smul_eq_mul]
    exact mul_lt_mul_of_pos_left hcost (inv_pos.mpr hh)

end WassersteinCell
