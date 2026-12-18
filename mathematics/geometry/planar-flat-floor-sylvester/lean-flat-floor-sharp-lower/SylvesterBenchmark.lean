import SylvesterFactors

open Set MeasureTheory intervalIntegral
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle
namespace NormalBody
variable (K : NormalBody)

def extendL (z : ℝ) := K.left (max 0 (min K.height z))

theorem extendL_cont : Continuous K.extendL := by
  unfold extendL
  apply K.left_continuous.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
  intro z
  exact ⟨le_max_left _ _, max_le K.height_pos.le (min_le_left _ _)⟩

theorem extendL_eq {z : ℝ} (hz : z ∈ Icc 0 K.height) : K.extendL z = K.left z := by
  simp [extendL,min_eq_right hz.2,max_eq_right hz.1]

def unitX (p : Plane) := (p.1 - K.extendL p.2)/K.extendedWidth p.2

def horizontalBenchmark (g : ℝ → ℝ) (k j : ℕ) (p : Plane) : ℝ :=
  g p.2 * ((K.unitX p)^k * (1-K.unitX p)^j)

theorem width_times_beta {y : ℝ} (hy : y ∈ Ioo 0 K.height) (g : ℝ → ℝ) (hg : 0 ≤ g y) (k j : ℕ) :
    (∫⁻ x : ℝ in K.slice y, ENNReal.ofReal (K.horizontalBenchmark g k j (x,y))) =
      ENNReal.ofReal (g y * K.extendedWidth y *
        ((k.factorial : ℝ)*j.factorial/((k+j+1).factorial : ℝ))) := by
  have hy' : y ∈ Icc 0 K.height := ⟨hy.1.le,hy.2.le⟩
  rw [(K.endpoints hy').2.2]
  let l := K.left y
  let r := K.right y
  let w := K.width y
  have hp : 0 < w := K.width_positive ⟨hy.1.le,hy.2⟩
  have he : r-l=w := rfl
  have hlr : l ≤ r := sub_nonneg.mp hp.le
  let f (u : ℝ) := u^k*(1-u)^j
  have hc (x : ℝ) : K.horizontalBenchmark g k j (x,y) = g y*f (x/w-l/w) := by
    simp only [horizontalBenchmark,unitX,K.extendL_eq hy',K.extendedWidth_eq hy',Prod.fst,Prod.snd,f,l,w,
      sub_div]
  simp_rw [hc]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hf : Continuous (fun x => g y*f (x/w-l/w)) := by dsimp [f]; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.intervalIntegrable l r).1]
  · rw [← intervalIntegral.integral_of_le hlr,intervalIntegral.integral_const_mul,integral_comp_div_sub f hp.ne',
      sub_self, ←sub_div,he,div_self hp.ne',smul_eq_mul]
    change ENNReal.ofReal (g y * (w * (∫ t in 0..1,t^k*(1-t)^j))) = _
    rw [betaReal_nat,K.extendedWidth_eq hy',←mul_assoc]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hu₀ : 0 ≤ x/w-l/w := by rw [←sub_div]; exact div_nonneg (sub_nonneg.mpr hx.1.le) hp.le
    have hu₁ : x/w-l/w ≤ 1 := by rw [←sub_div,div_le_one hp]; linarith [hx.2]
    exact mul_nonneg hg (mul_nonneg (pow_nonneg hu₀ _) (pow_nonneg (sub_nonneg.mpr hu₁) _))

theorem integrate_benchmark (g : ℝ → ℝ) (hg : Continuous g)
    (hn : ∀ y ∈ Icc 0 K.height, 0 ≤ g y) (k j : ℕ) :
    (∫⁻ p : Plane in K.carrier, ENNReal.ofReal (K.horizontalBenchmark g k j p)) =
      ENNReal.ofReal ((∫ y in 0..K.height, K.extendedWidth y*g y) *
        ((k.factorial : ℝ)*j.factorial/((k+j+1).factorial : ℝ))) := by
  let c : ℝ := (k.factorial : ℝ)*j.factorial/((k+j+1).factorial : ℝ)
  let f (p : Plane) := ENNReal.ofReal (K.horizontalBenchmark g k j p)
  have hf : Measurable f := by
    dsimp only [f,horizontalBenchmark,unitX]
    apply Measurable.ennreal_ofReal
    have M : Measurable fun p : Plane => (p.1-K.extendL p.2)/K.extendedWidth p.2 :=
      (measurable_fst.sub (K.extendL_cont.measurable.comp measurable_snd)).div
        (K.extendedWidth_continuous.measurable.comp measurable_snd)
    exact (hg.measurable.comp measurable_snd).mul ((M.pow_const _).mul
      ((measurable_const.sub M).pow_const _))
  rw [← lintegral_indicator K.compact.isClosed.measurableSet,Measure.volume_eq_prod,
    lintegral_prod_symm' _ (hf.indicator K.compact.isClosed.measurableSet)]
  have hS (y x : ℝ) : K.carrier.indicator f (x,y) =
      (K.slice y).indicator (fun x => f (x,y)) x := rfl
  have hm (y : ℝ) : MeasurableSet (K.slice y) := (K.slice_compact y).isClosed.measurableSet
  simp_rw [hS,lintegral_indicator (hm _)]
  have hAE : (fun y => ∫⁻ x : ℝ in K.slice y, f (x,y)) =ᵐ[(volume : Measure ℝ)]
      (Ioc 0 K.height).indicator (fun y => ENNReal.ofReal (K.extendedWidth y*g y*c)) := by
    have ha : ∀ᵐ y : ℝ ∂volume, y ≠ 0 ∧ y ≠ K.height := by
      have h0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 :=
        ae_iff.mpr (by simpa using (measure_singleton (μ:=volume) (0:ℝ)))
      have hH : ∀ᵐ y : ℝ ∂volume, y ≠ K.height :=
        ae_iff.mpr (by simpa using (measure_singleton (μ:=volume) K.height))
      filter_upwards [h0,hH] with y h1 h2 using ⟨h1,h2⟩
    filter_upwards [ha] with y hy
    by_cases h : y ∈ Ioc 0 K.height
    · rw [indicator_of_mem h]
      have hw : y ∈ Ioo 0 K.height := ⟨h.1,lt_of_le_of_ne h.2 hy.2⟩
      change (∫⁻ x : ℝ in K.slice y, ENNReal.ofReal (K.horizontalBenchmark g k j (x,y))) = _
      rw [K.width_times_beta hw g (hn y ⟨h.1.le,h.2⟩) k j]
      congr 2
      ring
    · rw [indicator_of_notMem h]
      have hE : K.slice y = ∅ := by
        ext x
        constructor
        · intro hx
          exfalso
          have H := K.heightBounds hx
          exact h ⟨lt_of_le_of_ne H.1 hy.1.symm,H.2⟩
        · exact False.elim
      rw [hE,Measure.restrict_empty,lintegral_zero_measure]
  rw [lintegral_congr_ae hAE,lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal,← intervalIntegral.integral_of_le K.height_pos.le,
    intervalIntegral.integral_mul_const]
  · exact ((K.extendedWidth_continuous.mul hg).mul (continuous_const (y:=c))).intervalIntegrable 0 K.height |>.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hw := K.width_nonneg y ⟨hy.1.le,hy.2⟩
    rw [K.extendedWidth_eq ⟨hy.1.le,hy.2⟩]
    have hh := hn y ⟨hy.1.le,hy.2⟩
    exact mul_nonneg (mul_nonneg hw hh) (by dsimp [c]; positivity)

end NormalBody
end SylvesterTriangle
