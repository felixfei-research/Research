import KleinGordonInteriorResidue

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem actual_real_source_eq_disk_source (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (t : ℝ) (ht : 0<t) (hu : t<firstOddResonance) :
    rayNonlinear (shiftedOddCoefficient c) (actualRealBorelRay c C q hc3 hC hq hc) t =
      nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc) (t:ℂ) := by
  let f := actualRealBorelRay c C q hc3 hC hq hc
  let U := diskExtendedBorel c C q hc3 hC hq hc
  have hcausal := actualRealBorelRay_causal c C q hc3 hC hq hc
  have hm : ∀ s∈Icc 0 t, f s=(1:ℂ) • U ((s:ℂ)*1) := by
    intro s hs;simp [f,U,actualRealBorelRay,hs.1]
  have he := actual_disk_integral_equation c C q hc3 hC hq hc (t:ℂ) (first_disk_real_good t ht hu)
  have h := actual_ray_source_matches_complex c U 1 f t hcausal hm t ⟨ht.le,le_rfl⟩
    (by simpa only [mul_one] using he.2.1)
  simpa only [mul_one,one_smul] using h

/-- A single actual nonlinear source endpoint serves every approach
through the full first disk, including the previous real-left approach.
The ±3 interior residue vector uses that same endpoint. -/
theorem actual_common_real_complex_interior_endpoint (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let μ : ℂ := (firstOddResonance:ℂ)
    ∃ Gμ : Wiener,
      Tendsto (nonlinearAnalyticSource c U) (nhdsWithin μ {p : ℂ | ‖p‖<firstOddResonance}) (nhds Gμ) ∧
      Tendsto (rayNonlinear (shiftedOddCoefficient c) (actualRealBorelRay c C q hc3 hC hq hc))
        (nhdsWithin firstOddResonance (Iio firstOddResonance)) (nhds Gμ) ∧
      Tendsto (fun p=> (p-μ) • U p) (nhdsWithin μ {p : ℂ | ‖p‖<firstOddResonance})
        (nhds ((2*μ)⁻¹ • thirdResonantProjection Gμ)) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let μ : ℂ := (firstOddResonance:ℂ)
  let l := nhdsWithin firstOddResonance (Iio firstOddResonance)
  obtain ⟨Gμ,hG,hR⟩ := actual_first_disk_interior_residue_limit c C q hc3 hC hq hc
  have hT : Tendsto (fun t:ℝ=>t) l (nhds firstOddResonance) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in l,0<t := hT.eventually (isOpen_Ioi.mem_nhds (show firstOddResonance∈Ioi 0 from lt_trans (by norm_num : (0:ℝ)<2) firstOddResonance_range.1))
  have hleft : ∀ᶠ t in l,t<firstOddResonance := self_mem_nhdsWithin
  have ht : Tendsto (fun t:ℝ=>(t:ℂ)) l (nhdsWithin μ {p:ℂ | ‖p‖<firstOddResonance}) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp hT,?_⟩
    filter_upwards [hpos,hleft] with t hp ht
    change ‖(t:ℂ)‖<firstOddResonance
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine ⟨Gμ,hG,?_,hR⟩
  apply Filter.Tendsto.congr' _ (hG.comp ht)
  filter_upwards [hpos,hleft] with t hp ht
  exact (actual_real_source_eq_disk_source c C q hc3 hC hq hc t hp ht).symm

end KGActual
#print axioms KGActual.actual_common_real_complex_interior_endpoint
