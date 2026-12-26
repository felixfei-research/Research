import LondonActualPolarizationGreenBound
import LondonActualCoulombMixedDerivative
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_cont_compact_bound {V:Type*}[NormedAddCommGroup V](f:E→V)(hf:Continuous f)
    {R:ℝ}(hs:∀x,R≤‖x‖→f x=0):∃B:ℝ,0≤B ∧ ∀x,‖f x‖≤B:=by
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:E) R).bddAbove_image hf.norm.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x
  by_cases hx:x∈closedBall (0:E) R
  · exact (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  · have H:R≤‖x‖:=by
      have H':¬dist x (0:E)≤R:=fun H=>hx (mem_closedBall.mpr H)
      rw [dist_zero_right] at H';exact (lt_of_not_ge H').le
    rw [hs x H,norm_zero];exact le_max_left _ _

lemma london_atomic_gradient_contDiff_one (f:E→ℝ)(hf:ContDiff ℝ 2 f):
    ContDiff ℝ 1 (londonAtomicGradient f):=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by norm_num:1+1≤(2:WithTop ℕ∞)))

lemma london_atomic_gradient_zero_near (f:E→ℝ)(hf:ContDiff ℝ 1 f)(x:E)(c:ℝ)
    (h:f=ᶠ[𝓝 x] fun _=>c):londonAtomicGradient f x=0:=by
  have hF:HasFDerivAt f (0:E→L[ℝ]ℝ) x:=(hasFDerivAt_const c x).congr_of_eventuallyEq h
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_zero]
  exact ((london_atomic_gradient_actual f hf).2 x).unique hF

lemma london_directional_charge_regular (f:E→ℝ)(hf:ContDiff ℝ 2 f)(p:E):
    ContDiff ℝ 1 (fun x=>inner ℝ p (londonAtomicGradient f x)):=
  contDiff_const.inner ℝ (london_atomic_gradient_contDiff_one f hf)

/-- The exact potential of a directional derivative charge is the
corresponding directional derivative of the original charge potential.
All convolution integrability follows from actual compact smooth support. -/
theorem actual_london_directional_charge_potential
    (hDim:Module.finrank ℝ E=3)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(p:E)
    {R:ℝ}(hR:0<R)(hs:∀x,R≤‖x‖→f x=0)(x:E):
    let G:=londonAtomicGradient f
    HasFDerivAt (londonChargePotential μ f) (innerSL ℝ (londonShiftedCoulomb μ G x)) x ∧
      londonChargePotential μ (fun z=>inner ℝ p (G z)) x=inner ℝ p (londonShiftedCoulomb μ G x):=by
  let G:=londonAtomicGradient f
  obtain ⟨hG,hD⟩:=london_atomic_gradient_actual f hf
  obtain ⟨hGS,hGI,C,hC,hGB⟩:=actual_london_compact_test_gradient μ f G hG hD hR hs
  obtain ⟨B,hB,hFB⟩:=london_cont_compact_bound f hf.continuous hs
  have hfS:∀z,R+1≤‖z‖→f z=0:=fun z h=>hs z (by linarith)
  have hP:=actual_london_charge_potential_derivative μ hDim f G hf.continuous hG hD hC hFB hGB hfS hGS x
  have hI:=actual_london_shifted_coulomb_integrable μ hDim G hG hGB hGS x
  refine ⟨hP,?_⟩
  rw [actual_london_charge_potential_shift]
  unfold londonShiftedCoulomb
  change (∫z,londonCoulombKernel 0 z*inner ℝ p (G (x+z)) ∂μ)=(innerSL ℝ p) (∫z,londonCoulombKernel 0 z • G (x+z) ∂μ)
  rw [←ContinuousLinearMap.integral_comp_comm _ hI]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z=>by simp)

/-- Exterior derivative of a normalized radial potential is exactly the
classical point dipole, by differentiating the exterior equality, not
by assuming the two-blob harmonic interaction. -/
theorem actual_london_directional_charge_exterior
    (hDim:Module.finrank ℝ E=3)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(p y:E)
    {R r:ℝ}(hR:0<R)(hs:∀x,R≤‖x‖→f x=0)
    (hr:0<r)(hExterior:∀x,r<dist x y→londonChargePotential μ f x=londonCoulombKernel x y)
    (x:E)(hx:r<dist x y):
    londonChargePotential μ (fun z=>inner ℝ p (londonAtomicGradient f z)) x=londonCoulombDirectional1 p (x-y):=by
  let G:=londonAtomicGradient f
  obtain ⟨hD,hPot⟩:=actual_london_directional_charge_potential μ hDim f hf p hR hs x
  have hLine:=actual_london_affine_deriv x p 0
  have hD':HasFDerivAt (londonChargePotential μ f) (innerSL ℝ (londonShiftedCoulomb μ G x)) (x+(0:ℝ)•p):=by simpa using hD
  have hD1:HasDerivAt (fun t:ℝ=>londonChargePotential μ f (x+t•p)) (inner ℝ p (londonShiftedCoulomb μ G x)) 0:=by
    rw [real_inner_comm]
    exact hD'.comp_hasDerivAt 0 hLine
  have hn:x-y≠0:=by
    apply sub_ne_zero.mpr;intro h;subst x;simpa using hr.trans hx
  have hD2:=actual_london_coulomb_directional1_deriv (x-y) p 0 (by simpa using hn)
  have hEq:(fun t:ℝ=>londonChargePotential μ f (x+t•p))=ᶠ[𝓝 0] (fun t:ℝ=>londonCoulombRaw (x-y+t•p)):=by
    have hDistCont:Continuous (fun t:ℝ=>dist (x+t•p) y):=by fun_prop
    have H:{t:ℝ|r<dist (x+t•p) y}∈𝓝 (0:ℝ):=(isOpen_lt continuous_const hDistCont).mem_nhds (by simpa using hx)
    filter_upwards [H] with t ht
    rw [hExterior _ ht,actual_london_coulomb_raw_eq]
    unfold londonCoulombKernel
    rw [show x+t•p-y=x-y+t•p by abel]
  have hE:=hD1.unique (hD2.congr_of_eventuallyEq hEq)
  rw [hPot]
  simpa using hE

#print axioms actual_london_directional_charge_potential
#print axioms actual_london_directional_charge_exterior
end
end LondonLower
