import OseenActualPhysicalPolar
import OseenFlatActualSign
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

theorem middleProfileEq (a ξ:ℝ) :
    flatProfile a (a/2) (5*a^2/8) ξ =
      (OseenFlat.Sf a (Real.cos ξ))^2+8*(OseenFlat.Vf a (Real.cos ξ))^2-4 := by
  unfold flatProfile OseenFlat.Sf OseenFlat.Vf
  rw [Real.cos_two_mul,Real.sin_two_mul]
  have h : Real.sin ξ^2 = 1-Real.cos ξ^2 := by linarith only [Real.sin_sq_add_cos_sq ξ]
  have hv : a*(5*a^2/8)*Real.sin ξ*(2*Real.sin ξ*Real.cos ξ) =
      (5/4)*a^2*(a*Real.cos ξ)*(1-Real.cos ξ^2) := by
    calc
      _ = (5/4)*a^2*(a*Real.cos ξ)*Real.sin ξ^2 := by ring
      _ = _ := by rw [h]
  rw [hv]
  ring

theorem lastProfileEq (ξ:ℝ) :
    flatProfile 1 0 (9/16) ξ =
      (OseenFlat.Slast (Real.cos ξ))^2+8*(OseenFlat.Vlast (Real.cos ξ))^2-4 := by
  unfold flatProfile OseenFlat.Slast OseenFlat.Vlast
  rw [Real.cos_two_mul,Real.sin_two_mul]
  have h : Real.sin ξ^2 = 1-Real.cos ξ^2 := by linarith only [Real.sin_sq_add_cos_sq ξ]
  have hv : 1*(9/16)*Real.sin ξ*(2*Real.sin ξ*Real.cos ξ) =
      (9/8)*Real.cos ξ*(1-Real.cos ξ^2) := by
    calc
      _ = (9/8)*Real.cos ξ*Real.sin ξ^2 := by ring
      _ = _ := by rw [h]
  rw [hv]
  ring

theorem middleMeanEq (a:ℝ) : flatMean a (a/2) (5*a^2/8) = OseenFlat.Fmid a := by
  unfold flatMean OseenFlat.Fmid OseenFlat.avg
  simp_rw [middleProfileEq]

theorem lastMeanEq : flatMean 1 0 (9/16)=OseenFlat.Flast := by
  unfold flatMean OseenFlat.Flast OseenFlat.avg
  simp_rw [lastProfileEq]

theorem actualMiddleTailS (a c:ℝ) (ha0:0≤a) (ha1:a≤1) (hc:|c|≤1) :
    |OseenFlat.Sf a c-OseenFlat.S0 a c|≤|a*c|^6/720 := by
  have hy : |a*c|≤1 := by rw [abs_mul,abs_of_nonneg ha0]; simpa using mul_le_mul ha1 hc (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have he : OseenFlat.Sf a c-OseenFlat.S0 a c = middleSerr (a*c) := by
    unfold OseenFlat.Sf OseenFlat.S0 middleSerr; ring
  rw [he]
  exact middleSerr_abs _ hy

theorem actualMiddleTailV (a c:ℝ) (ha0:0≤a) (ha1:a≤1) (hc:|c|≤1) :
    |OseenFlat.Vf a c-OseenFlat.V0 a c|≤|a*c|^5/80 := by
  have hy : |a*c|≤1 := by rw [abs_mul,abs_of_nonneg ha0]; simpa using mul_le_mul ha1 hc (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have he : OseenFlat.Vf a c-OseenFlat.V0 a c = -middleVerr (a*c) := by
    unfold OseenFlat.Vf OseenFlat.V0 middleVerr; ring
  rw [he,abs_neg]
  exact middleVerr_abs _ hy

theorem actualLastTailS (c:ℝ) (hc:|c|≤1) : |OseenFlat.Slast c-OseenFlat.St c|≤1/360 := by
  have he : OseenFlat.Slast c-OseenFlat.St c = -2*c4 c := by
    unfold OseenFlat.Slast OseenFlat.St c4; ring
  rw [he,abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ)≤0)]
  have h6 : |c|^6≤(1:ℝ)^6 := pow_le_pow_left₀ (abs_nonneg _) hc 6
  linarith only [c4_abs c hc,h6]

theorem actualLastTailV (c:ℝ) (hc:|c|≤1) : |OseenFlat.Vlast c-OseenFlat.Vt c|≤1/5040 := by
  have he : OseenFlat.Vlast c-OseenFlat.Vt c = -s5 c := by
    unfold OseenFlat.Vlast OseenFlat.Vt s5; ring
  rw [he,abs_neg]
  have h7 : |c|^7≤(1:ℝ)^7 := pow_le_pow_left₀ (abs_nonneg _) hc 7
  linarith only [s5_abs c hc,h7]

theorem actualMiddleBoundClosed (a:ℝ) (ha0:0≤a) (ha1:a≤1) :
    flatMean a (a/2) (5*a^2/8)≤-(7/16)*a^4+middleC*a^6 := by
  rw [middleMeanEq]
  have h := OseenFlat.actual_middle_avg_bound a ha0 ha1
    (fun c hc=>actualMiddleTailS a c ha0 ha1 hc) (fun c hc=>actualMiddleTailV a c ha0 ha1 hc)
  unfold middleC
  linarith only [h]

theorem actualLastBoundClosed : flatMean 1 0 (9/16)<13/50 := by
  rw [lastMeanEq]
  exact OseenFlat.actual_last_avg_bound actualLastTailS actualLastTailV

-- This instantiates the actual time schedule and finite-frequency recovery,
-- so no negative flat-time or angular-averaging premise remains.
theorem closedSphericalNegativeCompetitor :
    ∃ (T γ l0 l r r0:ℝ) (n:ℕ),
      32<T ∧ 0<γ ∧ 0<l0 ∧ l0<l ∧ l<r ∧ r<r0 ∧ r0<Real.pi ∧ 2≤n ∧
      physicalAngularEnergy (schedule T γ) (taper l0 l r r0) (taperSlope l0 l r r0) (n:ℝ) (Real.pi/2) l0 r0<0 := by
  obtain ⟨T,γ,hT,hγ,hJ⟩ := actualNegativeSchedule actualMiddleBoundClosed actualLastBoundClosed
  have hK : 0≤scheduleBound γ := by unfold scheduleBound; positivity
  obtain ⟨l0,l,r,r0,n,h0,h1,h2,h3,h4,hn,hE⟩ :=
    finiteAngularCompetitor (schedule T γ) (scheduleBound γ) hK (schedule_measurable T γ)
      (fun t ht=>schedule_uniform T γ hT.le hγ t ht) hJ
  exact ⟨T,γ,l0,l,r,r0,n,hT,hγ,h0,h1,h2,h3,h4,hn,hE⟩

#print axioms actualMiddleBoundClosed
#print axioms actualLastBoundClosed
#print axioms closedSphericalNegativeCompetitor
end OseenRecovery
