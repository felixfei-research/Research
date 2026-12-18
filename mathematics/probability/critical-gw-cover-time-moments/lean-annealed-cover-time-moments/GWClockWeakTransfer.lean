import GWClockCoupling
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology Set
noncomputable section
namespace GWCover

theorem weak_of_clock_couplings
    (μ ν : ℕ→ProbabilityMeasure ℝ≥0) (ρ : ProbabilityMeasure ℝ≥0)
    (π : ℕ→Measure (ℝ≥0×ℝ≥0)) (hπ : ∀ i,IsProbabilityMeasure (π i))
    (hfst : ∀ i,Measure.map Prod.fst (π i)=(μ i:Measure ℝ≥0))
    (hsnd : ∀ i,Measure.map Prod.snd (π i)=(ν i:Measure ℝ≥0))
    (weak : Tendsto μ atTop (𝓝 ρ))
    (hsq : Tendsto (fun i=>(∫⁻ z,ENNReal.ofReal (dist z.1 z.2 ^2) ∂π i)) atTop (𝓝 0)) :
    Tendsto ν atTop (𝓝 ρ) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat
  have hc : ∀ F : Set ℝ≥0,IsClosed F → atTop.limsup (fun i=>(ν i:Measure ℝ≥0) F)≤
      (ρ:Measure ℝ≥0) F := by
    intro F hF
    let δ : ℕ→ℝ := fun k=>1/(k+1)
    have hδ (k : ℕ) : 0<δ k := by dsimp [δ]; positivity
    have hdlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_lintegral_thickenedIndicator_of_isClosed (ρ:Measure ℝ≥0) hF hδ hdlim)
    intro k
    let f := thickenedIndicator (hδ k) F
    let L : ℝ≥0 := (δ k).toNNReal⁻¹
    have hL : LipschitzWith L f := lipschitzWith_thickenedIndicator (hδ k) F
    have hfw := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp weak) f
    have hwε (j : ℕ) : atTop.limsup (fun i=>(ν i:Measure ℝ≥0) F)≤
        (∫⁻ y,(f y:ℝ≥0∞) ∂(ρ:Measure ℝ≥0)) + ENNReal.ofReal ((L:ℝ)*δ j) := by
      let a : ℝ≥0∞ := ENNReal.ofReal ((L:ℝ)*δ j)
      let b : ℝ≥0∞ := ENNReal.ofReal ((L:ℝ)/(4*δ j))
      have hb : b≠⊤ := ENNReal.ofReal_ne_top
      have hpt (z : ℝ≥0×ℝ≥0) : (f z.2:ℝ≥0∞)≤(f z.1:ℝ≥0∞)+a+
          b*ENNReal.ofReal (dist z.1 z.2 ^2) := by
        have hbound : (f z.2:ℝ) ≤ (f z.1:ℝ)+(L:ℝ)*dist z.1 z.2 := by
          have hh := hL.dist_le_mul z.2 z.1
          rw [NNReal.dist_eq,dist_comm z.2 z.1] at hh
          linarith [le_abs_self ((f z.2:ℝ)-(f z.1:ℝ))]
        have hYoung : dist z.1 z.2 ≤ δ j + dist z.1 z.2 ^2/(4*δ j) := by
          have hh := sq_nonneg (dist z.1 z.2-2*δ j)
          rw [←sub_le_iff_le_add',le_div_iff₀ (show 0<4*δ j by positivity)]
          nlinarith
        have hnon : 0≤((L:ℝ) / (4*δ j)) := by positivity
        have he := ENNReal.ofReal_le_ofReal (show (f z.2:ℝ) ≤
            ((f z.1:ℝ)+(L:ℝ)*δ j)+((L:ℝ)/(4*δ j))*dist z.1 z.2^2 by
          have hh := mul_le_mul_of_nonneg_left hYoung (NNReal.coe_nonneg L)
          linarith [show (L:ℝ)*(dist z.1 z.2 ^2/(4*δ j)) =
            ((L:ℝ)/(4*δ j))*dist z.1 z.2^2 by ring])
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hnon] at he
        simpa only [a,b,ENNReal.ofReal_coe_nnreal] using he
      have hMass (i : ℕ) : (ν i:Measure ℝ≥0) F≤
          (∫⁻ y,(f y:ℝ≥0∞) ∂(μ i:Measure ℝ≥0)) + a +
             b*(∫⁻ z,ENNReal.ofReal (dist z.1 z.2 ^2) ∂π i) := by
        letI := hπ i
        refine (measure_le_lintegral_thickenedIndicator _ hF.measurableSet (hδ k)).trans ?_
        change (∫⁻ y,(f y:ℝ≥0∞) ∂(ν i:Measure ℝ≥0))≤_
        rw [←hsnd,lintegral_map (by fun_prop) (by fun_prop)]
        refine (lintegral_mono hpt).trans_eq ?_
        rw [lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop),lintegral_const,measure_univ,mul_one,
          lintegral_const_mul'' _ (by fun_prop)]
        have hmap := lintegral_map (μ:=π i) (f:=fun y : ℝ≥0=>(f y:ℝ≥0∞))
          (g:=Prod.fst) (by fun_prop) (by fun_prop)
        rw [hfst i] at hmap
        rw [←hmap]
      have ht : Tendsto (fun i=>(∫⁻ y,(f y:ℝ≥0∞) ∂(μ i:Measure ℝ≥0))+a+
            b*(∫⁻ z,ENNReal.ofReal (dist z.1 z.2 ^2) ∂π i)) atTop
          (𝓝 ((∫⁻ y,(f y:ℝ≥0∞) ∂(ρ:Measure ℝ≥0))+a)) := by
        have ha := hfw.add (tendsto_const_nhds (x:=a))
        have hh := ha.add (ENNReal.Tendsto.const_mul (a:=b) hsq (Or.inr hb))
        simpa using hh
      exact (limsup_le_limsup (Eventually.of_forall hMass)).trans_eq ht.limsup_eq
    have hε : Tendsto (fun j=>(∫⁻ y,(f y:ℝ≥0∞) ∂(ρ:Measure ℝ≥0))+ENNReal.ofReal ((L:ℝ)*δ j))
        atTop (𝓝 (∫⁻ y,(f y:ℝ≥0∞) ∂(ρ:Measure ℝ≥0))) := by
      have hl := hdlim.const_mul (L:ℝ)
      have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl
      have he0 : Tendsto (fun j=>ENNReal.ofReal ((L:ℝ)*δ j)) atTop (𝓝 0) := by simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using he
      simpa only [add_zero] using (tendsto_const_nhds (x:=∫⁻ y,(f y:ℝ≥0∞) ∂(ρ:Measure ℝ≥0))).add he0
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hε hwε
  intro G hG
  have ho := (limsup_measure_closed_le_iff_liminf_measure_open_ge (L:=atTop)).mp hc G hG
  have hconv : ENNReal.ofNNReal (liminf (fun i=>ν i G) atTop) =
      liminf (fun i=>(ν i:Measure ℝ≥0) G) atTop := by
    have hv := Monotone.map_liminf_of_continuousAt (F:=atTop) ENNReal.coe_mono (ν · G)
      ENNReal.continuous_coe.continuousAt
      (IsBoundedUnder.isCoboundedUnder_ge ⟨1,by simp⟩) (show IsBoundedUnder (· ≥ ·) atTop (ν · G) from ⟨0,by simp⟩)
    simpa only [Function.comp_def,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hv
  rw [←hconv] at ho
  exact ENNReal.coe_le_coe.mp (by simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using ho)

#print axioms weak_of_clock_couplings
end GWCover
