import LiebActualACApproximation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The genuine one-dimensional Sobolev locality needed for norm chain
continuity: a literal AC representative has its prescribed derivative
almost everywhere by Lebesgue differentiation, and the derivative
vanishes almost everywhere on a level set. No assumed zero-set locality. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_AC_interval_derivative_ae
    (a da : ℝ→ℝ) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da) :
    ∀ᵐ t ∂volume,HasDerivAt a (da t) t := by
  have hEq (t : ℝ) : a t=a 0+∫ z in (0:ℝ)..t,da z := by
    by_cases ht:0≤t
    · rw [intervalIntegral.integral_of_le ht,←integral_Icc_eq_integral_Ioc,←hRep 0 t ht]
      ring
    · have ht' : t≤0 := le_of_not_ge ht
      rw [intervalIntegral.integral_symm (f:=da) t 0]
      rw [intervalIntegral.integral_of_le ht',←integral_Icc_eq_integral_Ioc,←hRep t 0 ht']
      ring
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hd.locallyIntegrable (by norm_num : (1:ℝ≥0∞)≤2))] with t ht
  have h := (ht 0).const_add (a 0)
  have he : a=(fun t=>a 0+∫ z in (0:ℝ)..t,da z) := funext hEq
  rwa [←he] at h

theorem actual_scalar_derivative_level_locality
    (a da : ℝ→ℝ) (hD : ∀ᵐ x ∂volume,HasDerivAt a (da x) x) (c : ℝ) :
    ∀ᵐ x ∂volume,a x=c→da x=0 := by
  let S := {x : ℝ|a x=c}
  let T := {x ∈ S|𝓝[S∩Ioi x] x=⊥}
  have hT : T.Countable := countable_setOf_isolated_right_within
  filter_upwards [hD,hT.ae_notMem volume] with x hx hnot ha
  have hs : x∈S := ha
  have hn : 𝓝[S∩Ioi x] x≠⊥ := fun h=>hnot ⟨hs,h⟩
  letI : NeBot (𝓝[S∩Ioi x] x) := ⟨hn⟩
  have hE : ∀ᶠ y in 𝓝[S∩Ioi x] x,a y=c := by
    filter_upwards [self_mem_nhdsWithin (a:=x) (s:=S∩Ioi x)] with y hy
    exact hy.1
  have hSub : S∩Ioi x⊆({x}ᶜ : Set ℝ) := by
    intro y hy
    exact fun he=>hy.2.ne' (by simpa using he)
  have hF : ∃ᶠ y in 𝓝[≠] x,a y=c :=
    hE.frequently.filter_mono (nhdsWithin_mono x hSub)
  rw [←hx.deriv]
  exact deriv_zero_of_frequently_const hF

theorem actual_AC_level_locality
    (a da : ℝ→ℝ) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da) (c : ℝ) :
    ∀ᵐ x ∂volume,a x=c→da x=0 :=
  actual_scalar_derivative_level_locality a da (actual_AC_interval_derivative_ae a da hd hRep) c

theorem actual_scalar_Sobolev_approximation_locality
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hD : ∀ n t,HasDerivAt (a n) (da n t) t)
    (hS : Tendsto (fun n=>∫ z,(a n z-a0 z)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ z,(da n z-da0 z)^2) atTop (𝓝 0)) (c : ℝ) :
    ∀ᵐ x ∂volume,a0 x=c→da0 x=0 := by
  obtain ⟨A,hEq,_,_,hRepA,_⟩ := actual_AC_representative_from_strong_approximants a da a0 da0 ha ha0 hd hd0
    (fun n=>actual_classical_derivative_interval_representation (a n) (da n) (hd n) (hD n)) hS hSd
  filter_upwards [hEq,actual_AC_level_locality A da0 hd0 hRepA c] with x hx hLocal
  simpa only [hx] using hLocal

#print axioms actual_AC_interval_derivative_ae
#print axioms actual_scalar_derivative_level_locality
#print axioms actual_AC_level_locality
#print axioms actual_scalar_Sobolev_approximation_locality
end
end LiebFiniteSpinSewing
