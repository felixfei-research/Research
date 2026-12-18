import MottKubo
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace MottCoefficient

def physicalWindow (ν : ℝ) : Set (ℝ×ℝ) :=
  {z | 0<z.1 ∧ z.2<0 ∧ z.1-z.2∈Ioc 0 ν}

noncomputable def physicalConductivity (Φ : Measure (ℝ×ℝ)) (ν : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, (physicalWindow ν).indicator (fun z=>ENNReal.ofReal (Real.pi/(z.1-z.2))) z ∂Φ

noncomputable def physicalRescaledVelocity (Φ : Measure (ℝ×ℝ)) (ν : ℝ) : Measure (ℝ×ℝ) :=
  (ENNReal.ofReal (ν^4*(Real.log (1/ν))^2))⁻¹ • Φ.map (fun z=>(z.1/ν,z.2/ν))

theorem physical_transport_normalization (Φ : Measure (ℝ×ℝ)) {ν : ℝ}
    (hν : 0<ν) (hν1 : ν<1) :
    (weightedStrip (physicalRescaledVelocity Φ ν) 0).toReal =
      (physicalConductivity Φ ν).toReal/(ν^3*(Real.log (1/ν))^2) := by
  let Se := fun z : ℝ×ℝ=>(z.1/ν,z.2/ν)
  let g := (window 0).indicator (fun z : ℝ×ℝ => ENNReal.ofReal (Real.pi/(z.1-z.2)))
  have hm : Measurable g :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_fst.sub measurable_snd))).indicator
      (window_meas 0)
  have hSe : Measurable Se := (measurable_fst.div_const _).prodMk (measurable_snd.div_const _)
  have hEq (z : ℝ×ℝ) : Se z∈window 0 ↔ z∈physicalWindow ν := by
    change (0<z.1/ν ∧ z.2/ν<0 ∧ z.1/ν-z.2/ν∈Ioc 0 1) ↔
      0<z.1 ∧ z.2<0 ∧ z.1-z.2∈Ioc 0 ν
    rw [←sub_div]
    simp only [mem_Ioc, div_pos_iff,div_neg_iff,hν, not_lt_of_ge hν.le,and_true,and_false,
      or_false,false_or,div_le_one hν]
  have hF : (∫⁻ z,g (Se z) ∂Φ)=ENNReal.ofReal ν*physicalConductivity Φ ν := by
    unfold physicalConductivity
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    by_cases hz : z∈physicalWindow ν
    · dsimp only [g]
      rw [indicator_of_mem ((hEq z).2 hz),indicator_of_mem hz,
        ←ENNReal.ofReal_mul hν.le]
      congr 1
      change Real.pi/(z.1/ν-z.2/ν)=ν*(Real.pi/(z.1-z.2))
      rw [←sub_div,div_div_eq_mul_div]
      ring
    · dsimp only [g]
      rw [indicator_of_notMem (fun h=>(hz ((hEq z).1 h))),indicator_of_notMem hz,mul_zero]
  have hL : 0<Real.log (1/ν) := Real.log_pos ((lt_div_iff₀ hν).2 (by linarith))
  change (∫⁻ z,g z ∂(ENNReal.ofReal (ν^4*(Real.log (1/ν))^2))⁻¹ • Φ.map Se).toReal=_
  rw [lintegral_smul_measure,lintegral_map hm hSe,hF,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hν.le]
  field_simp [hν.ne',hL.ne']

theorem physical_coefficient_extraction (Φ : Measure (ℝ×ℝ)) {n γ C : ℝ}
    (hγ : 0<γ) (hC : 0≤C)
    (hStrip : ∀ δ∈Ioo (0:ℝ) 1,
      Tendsto (fun ν=>(weightedStrip (physicalRescaledVelocity Φ ν) δ).toReal)
        (𝓝[>] 0) (𝓝 ((weightedStrip (mottVelocity n γ) δ).toReal)))
    (hTail : ∀ δ∈Ioo (0:ℝ) 1, ∀ᶠ ν : ℝ in 𝓝[>] 0,
      |(weightedStrip (physicalRescaledVelocity Φ ν) 0).toReal-
        (weightedStrip (physicalRescaledVelocity Φ ν) δ).toReal|≤C*δ^3) :
    Tendsto (fun ν=>(physicalConductivity Φ ν).toReal/(ν^3*(Real.log (1/ν))^2))
      (𝓝[>] 0) (𝓝 (Real.pi*n^2/(6*γ^3))) := by
  apply (coefficient_from_velocity_limit hγ hC (physicalRescaledVelocity Φ) hStrip hTail).congr'
  have ht : ∀ᶠ ν : ℝ in 𝓝[>] 0,ν<1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),ht] with ν hν hν1
  exact physical_transport_normalization Φ hν hν1

end MottCoefficient
