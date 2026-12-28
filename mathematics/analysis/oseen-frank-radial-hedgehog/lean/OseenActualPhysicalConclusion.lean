import OseenActualFullEnergy
import OseenActualOpenStableRegion
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

def actualSplayIntegral (T γ l0 l r r0 N:ℝ) := ∫ y in euclideanUnitBall,actualSplayDensity T γ l0 l r r0 N y
def actualTwistIntegral (T γ l0 l r r0 N:ℝ) := ∫ y in euclideanUnitBall,actualTwistDensity T γ l0 l r r0 N y
def actualBendIntegral (T γ l0 l r r0 N:ℝ) := ∫ y in euclideanUnitBall,actualBendDensity T γ l0 l r r0 N y

theorem actualRadialFullIntegral : (∫ y in euclideanUnitBall,actualRadialDensity y)=16*Real.pi := by
  rw [←radialPenaltyIntegral]
  apply setIntegral_congr_ae
  · unfold euclideanUnitBall vdot; exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  · have h : ∀ᵐ y:Vec3, y 1≠0 := by
      rw [ae_iff]; simpa using planeNull
    filter_upwards [h] with y hy _
    exact actualRadialDensity_eq y (ballRadiusPositive y (by intro h0; apply hy; simp [h0])).ne'

theorem actualEnergySplit (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    actualSplayIntegral T γ l0 l r r0 N + 8*actualBendIntegral T γ l0 l r r0 N=
      16*Real.pi+(2*Real.pi)*physicalAngularEnergy (schedule T γ) (taper l0 l r r0) (taperSlope l0 l r r0) N (Real.pi/2) l0 r0 := by
  obtain ⟨hs,_,hb⟩:=actualEnergyIntegrabilities T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  have he:=cartEnergyEquality T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  change (∫ y in euclideanUnitBall,actualSplayDensity T γ l0 l r r0 N y+8*actualBendDensity T γ l0 l r r0 N y)=_ at he
  rw [MeasureTheory.integral_add hs (hb.const_mul 8),MeasureTheory.integral_const_mul] at he
  exact he

theorem actualOpenFrankLowering (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N)
    (hE:physicalAngularEnergy (schedule T γ) (taper l0 l r r0) (taperSlope l0 l r r0) N (Real.pi/2) l0 r0<0) :
    IsOpen (stableLoweringRegion (actualSplayIntegral T γ l0 l r r0 N-16*Real.pi) (actualTwistIntegral T γ l0 l r r0 N) (actualBendIntegral T γ l0 l r r0 N)) ∧
    (stableLoweringRegion (actualSplayIntegral T γ l0 l r r0 N-16*Real.pi) (actualTwistIntegral T γ l0 l r r0 N) (actualBendIntegral T γ l0 l r r0 N)).Nonempty := by
  apply actual_nonempty_open_stableLowering
  · apply MeasureTheory.integral_nonneg
    intro y; exact sq_nonneg _
  · have he:=actualEnergySplit T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
    nlinarith only [he,mul_neg_of_pos_of_neg (by positivity : 0<2*Real.pi) hE]

#print axioms actualRadialFullIntegral
#print axioms actualOpenFrankLowering
end OseenRecovery
