import WassersteinQuantileLp

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1000000

abbrev unif01 : Measure ℝ := volume.restrict (Ioo 0 1)
abbrev gaussian2 : Measure (ℝ×ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
abbrev uniform2 : Measure (ℝ×ℝ) := unif01.prod unif01

theorem gaussianCDF_meas : Measurable gaussianCDF := gaussianCDF_strictMono.monotone.measurable

theorem realCDF_gauss_in01 (x : ℝ) : gaussianCDF x ∈ Ioo (0:ℝ) 1 := by
  rw [← GaussianCDF_range]
  exact ⟨x,rfl⟩

theorem gaussianCDF_pushforward : (gaussianReal 0 1).map gaussianCDF = unif01 := by
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).map gaussianCDF) :=
    Measure.isProbabilityMeasure_map gaussianCDF_meas.aemeasurable
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply gaussianCDF_meas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases h0 : y≤0
  · have E₁ : gaussianCDF ⁻¹' Iic y = ∅ := by
      ext x; simp only [mem_preimage,mem_Iic,mem_empty_iff_false,iff_false]
      exact fun hx => not_lt_of_ge (hx.trans h0) (realCDF_gauss_in01 x).1
    have E₂ : Iic y ∩ Ioo 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_empty_iff_false,iff_false]
      exact fun hx => not_lt_of_ge (hx.1.trans h0) hx.2.1
    rw [E₁,E₂]; simp
  by_cases h1 : 1≤y
  · have E₁ : gaussianCDF ⁻¹' Iic y = univ := by
      ext x
      subst_vars
      simp only [mem_preimage,mem_Iic,mem_univ,iff_true]
      exact (realCDF_gauss_in01 x).2.le.trans h1
    have E₂ : Iic y ∩ Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 :=
      Set.inter_eq_right.mpr fun x hx => hx.2.le.trans h1
    rw [E₁,E₂,measure_univ,Real.volume_Ioo]
    norm_num
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨lt_of_not_ge h0,lt_of_not_ge h1⟩
  obtain ⟨x,hx⟩ := GaussianCDF_range.ge hy
  have E₁ : gaussianCDF ⁻¹' Iic y = Iic x := by
    ext z; change gaussianCDF z ≤ y ↔ z≤x
    rw [←hx]
    exact gaussianCDF_strictMono.le_iff_le
  have E₂ : Iic y ∩ Ioo (0:ℝ) 1 = Ioc (0:ℝ) y := by
    ext z
    simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_lt hy.2⟩⟩
  rw [E₁,E₂,Real.volume_Ioc,sub_zero, ←hx,gaussianCDF,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

def gaussianCoordinatePair (z : ℝ×ℝ) : ℝ×ℝ := (gaussianCDF z.1,gaussianCDF z.2)

theorem GaussianPair_pushforward : gaussian2.map gaussianCoordinatePair = uniform2 := by
  unfold uniform2
  rw [← gaussianCDF_pushforward]
  exact (Measure.map_prod_map _ _ gaussianCDF_meas gaussianCDF_meas).symm

end HermiteGap
