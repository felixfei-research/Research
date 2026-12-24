import LiebActualCompactHilbertWavefieldFibre

/-! The actual one-coordinate wavefunction marginal in the manuscript.
For strong compact-smooth Sobolev approximation on the full product,
the literal fibre norm sqrt(int f²) has a nonnegative continuous AC
representative, the true gradient ratio, and the kinetic estimate.
No ambient L² separability or marginal regularity is assumed. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]

theorem actual_Hilbert_fibre_inner_product (f d : ℝ×Y→V) (t : ℝ)
    (hf : MemLp (fun y=>f (t,y)) 2 ν) (hd : MemLp (fun y=>d (t,y)) 2 ν) :
    inner ℝ (actualHilbertFibreL2 ν f t) (actualHilbertFibreL2 ν d t)=∫ y,inner ℝ (f (t,y)) (d (t,y)) ∂ν := by
  simp only [actualHilbertFibreL2,dif_pos hf,dif_pos hd,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hd.coeFn_toLp] with y hy hz
  rw [hy,hz]

theorem actual_Hilbert_fibre_gradient_ratio (f d : ℝ×Y→V) (t : ℝ)
    (hf : MemLp (fun y=>f (t,y)) 2 ν) (hd : MemLp (fun y=>d (t,y)) 2 ν) :
    inner ℝ (actualHilbertDirection (actualHilbertFibreL2 ν f t)) (actualHilbertFibreL2 ν d t)=
      (Real.sqrt (∫ y,‖f (t,y)‖^2 ∂ν))⁻¹ * (∫ y,inner ℝ (f (t,y)) (d (t,y)) ∂ν) := by
  rw [actualHilbertDirection,real_inner_smul_left,actual_Hilbert_fibre_inner_product ν f d t hf hd]
  rw [←actual_Hilbert_fibre_L2_norm ν f t hf,Real.sqrt_sq (norm_nonneg _)]

theorem actual_Hilbert_wavefunction_marginal_sobolev
    (F D : ℕ→ℝ×Y→V) (f d : ℝ×Y→V)
    (hF : ∀ n,Continuous (F n)) (hD : ∀ n,Continuous (D n))
    (hKF : ∀ n,HasCompactSupport (F n)) (hKD : ∀ n,HasCompactSupport (D n))
    (hDer : ∀ n t y,HasDerivAt (fun s=>F n (s,y)) (D n (t,y)) t)
    (hf : MemLp f 2 ((volume : Measure ℝ).prod ν)) (hd : MemLp d 2 ((volume : Measure ℝ).prod ν))
    (hS : Tendsto (fun n=>∫ z,‖F n z-f z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ z,‖D n z-d z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0)) :
    let b (t : ℝ) := (Real.sqrt (∫ y,‖f (t,y)‖^2 ∂ν))⁻¹ * (∫ y,inner ℝ (f (t,y)) (d (t,y)) ∂ν)
    ∃ a : ℝ→ℝ,(∀ t,0≤a t) ∧ Continuous a ∧ MemLp a 2 ∧ MemLp b 2 ∧
      (a=ᵐ[volume] fun t=>Real.sqrt (∫ y,‖f (t,y)‖^2 ∂ν)) ∧
      HasACIntervalRepresentation a b ∧
      (∫ t,(a t)^2)=∫ z,‖f z‖^2 ∂(volume : Measure ℝ).prod ν ∧
      (∫ t,(b t)^2)≤∫ z,‖d z‖^2 ∂(volume : Measure ℝ).prod ν := by
  dsimp only
  let U (n : ℕ) := actualHilbertFibreL2 ν (F n)
  let W (n : ℕ) := actualHilbertFibreL2 ν (D n)
  let u := actualHilbertFibreL2 ν f
  let w := actualHilbertFibreL2 ν d
  let b (t : ℝ) := (Real.sqrt (∫ y,‖f (t,y)‖^2 ∂ν))⁻¹ * (∫ y,inner ℝ (f (t,y)) (d (t,y)) ∂ν)
  let b0 (t : ℝ) := inner ℝ (actualHilbertDirection (u t)) (w t)
  have hFM (n) : MemLp (F n) 2 ((volume : Measure ℝ).prod ν) := (hF n).memLp_of_hasCompactSupport (hKF n)
  have hDM (n) : MemLp (D n) 2 ((volume : Measure ℝ).prod ν) := (hD n).memLp_of_hasCompactSupport (hKD n)
  obtain ⟨hu,hU,hSU⟩ := actual_Hilbert_fibre_L2_strong_approximation volume ν F f hFM hf
    (fun n=>(actual_compact_Hilbert_wavefield_fibre_continuous ν (F n) (hF n) (hKF n)).aestronglyMeasurable) hS
  obtain ⟨hw,hW,hSW⟩ := actual_Hilbert_fibre_L2_strong_approximation volume ν D d hDM hd
    (fun n=>(actual_compact_Hilbert_wavefield_fibre_continuous ν (D n) (hD n) (hKD n)).aestronglyMeasurable) hSd
  obtain ⟨a,hA,hAc,haM,hbM,hRep,hE⟩ := actual_Hilbert_norm_Sobolev_representative_general
    U W u w hU hu hW hw
      (fun n t=>actual_compact_Hilbert_wavefield_fibre_derivative ν (F n) (D n) (hF n) (hD n) (hKF n) (hKD n) (hDer n) t)
      hSU hSW
  have hAN : ∀ t,0≤a t := by
    have hEq : (fun t=>max (a t) 0)=ᵐ[volume] a := by
      filter_upwards [hA] with t ht
      rw [ht,max_eq_left (norm_nonneg _)]
    have hAll := MeasureTheory.Measure.eq_of_ae_eq hEq (hAc.max continuous_const) hAc
    intro t
    exact (le_max_right (a t) 0).trans_eq (congrFun hAll t)
  have hSq : a=ᵐ[volume] fun t=>Real.sqrt (∫ y,‖f (t,y)‖^2 ∂ν) := by
    filter_upwards [hA,actual_Hilbert_fibre_L2_ae volume ν f hf] with t ht hft
    rw [ht,←actual_Hilbert_fibre_L2_norm ν f t hft,Real.sqrt_sq (norm_nonneg _)]
  have hB : b0=ᵐ[volume] b := by
    filter_upwards [actual_Hilbert_fibre_L2_ae volume ν f hf,actual_Hilbert_fibre_L2_ae volume ν d hd] with t hft hdt
    exact actual_Hilbert_fibre_gradient_ratio ν f d t hft hdt
  have hbM' : MemLp b 2 := hbM.ae_eq hB
  have hRep' : HasACIntervalRepresentation a b := by
    intro s t hst
    have hEq : b0=ᵐ[volume.restrict (Icc s t)] b := ae_restrict_of_ae hB
    rw [←integral_congr_ae hEq]
    exact hRep s t hst
  have hMass : (∫ t,(a t)^2)=∫ z,‖f z‖^2 ∂(volume : Measure ℝ).prod ν := by
    have he : (fun t=>(a t)^2)=ᵐ[volume] fun t=>‖u t‖^2 := hA.fun_comp (fun z=>z^2)
    exact (integral_congr_ae he).trans (actual_Hilbert_fibre_L2_norm_square_integrable volume ν f hf).2
  have hBD : (∫ t,(b t)^2)≤∫ z,‖d z‖^2 ∂(volume : Measure ℝ).prod ν := by
    have he : (fun t=>(b0 t)^2)=ᵐ[volume] fun t=>(b t)^2 := hB.fun_comp (fun z=>z^2)
    rw [←integral_congr_ae he,←(actual_Hilbert_fibre_L2_norm_square_integrable volume ν d hd).2]
    exact hE
  exact ⟨a,hAN,hAc,haM,hbM',hSq,hRep',hMass,hBD⟩

#print axioms actual_Hilbert_fibre_inner_product
#print axioms actual_Hilbert_fibre_gradient_ratio
#print axioms actual_Hilbert_wavefunction_marginal_sobolev
end LiebFiniteSpinSewing

