import OseenActualGeneralFrank
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

def frankDifferenceDensity (T γ l0 l r r0 N:ℝ) (k:Fin 3→ℝ) (y:Vec3) :=
  frankDensity (cartField T γ l0 l r r0 N) (Jcart T γ l0 l r r0 N) k y-
  frankDensity radialCartesian radialGradient k y

theorem frankDifferenceSupported (T γ l0 l r r0 N:ℝ) (k:Fin 3→ℝ) :
    ∀ᵐ y∂volume,y∉euclideanUnitBall→frankDifferenceDensity T γ l0 l r r0 N k y=0 := by
  filter_upwards [aeRadiusNotOne] with y hy
  intro hn
  rw [memBallRadius] at hn
  have hh:1<radius y:=lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hy)
  unfold frankDifferenceDensity frankDensity splayDensity twistDensity bendDensity
  rw [cartExteriorRadial T γ l0 l r r0 N y hh.le,cartExteriorDerivative T γ l0 l r r0 N y hh]
  ring

theorem compressedFrankDensityAE (T γ l0 l r r0 N s:ℝ) (k:Fin 3→ℝ)
    (hs:0<s) (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    ∀ᵐ y∂volume,
      frankDensity (compressedField T γ l0 l r r0 N s) (compressedGradient T γ l0 l r r0 N s) k y -
        frankDensity radialCartesian radialGradient k y =
        s^2*frankDifferenceDensity T γ l0 l r r0 N k (s • y) := by
  filter_upwards [compressedGradientAE T γ l0 l r r0 N s hs hT hγ h1 h2 h3 hN,nonzeroAE] with y hy h0
  have hfirst : frankDensity (compressedField T γ l0 l r r0 N s) (compressedGradient T γ l0 l r r0 N s) k y =
      s^2*frankDensity (cartField T γ l0 l r r0 N) (Jcart T γ l0 l r r0 N) k (s • y) := by
    rw [←frankDensityScale (cartField T γ l0 l r r0 N) (Jcart T γ l0 l r r0 N) k s (s • y)]
    unfold frankDensity splayDensity twistDensity bendDensity compressedField
    rw [hy]
  have hrad:frankDensity radialCartesian radialGradient k y=s^2*frankDensity radialCartesian radialGradient k (s • y) := by
    rw [←frankDensityScale radialCartesian radialGradient k s (s • y)]
    unfold frankDensity splayDensity twistDensity bendDensity
    rw [radialScale s y hs,radialGradientScale s y hs h0]
  rw [hfirst,hrad]
  unfold frankDifferenceDensity
  ring

theorem compressedFrankEnergyDifference (T γ l0 l r r0 N s:ℝ) (k:Fin 3→ℝ)
    (hs:1≤s) (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    frankEnergy (compressedField T γ l0 l r r0 N s) (compressedGradient T γ l0 l r r0 N s) k-
      frankEnergy radialCartesian radialGradient k =
      s⁻¹*(frankEnergy (cartField T γ l0 l r r0 N) (Jcart T γ l0 l r r0 N) k-frankEnergy radialCartesian radialGradient k) := by
  have hs0:0<s:=by linarith
  obtain ⟨ha,hb,hc⟩:=compressedEnergyIntegrabilities T γ l0 l r r0 N s hs0 hT hγ hp0 h1 h2 h3 hp1 hN
  obtain ⟨hr1,hr2,hr3⟩:=radialEnergyIntegrabilities
  obtain ⟨hu1,hu2,hu3⟩:=actualEnergyIntegrabilities T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  have hcu1:IntegrableOn (splayDensity (Jcart T γ l0 l r r0 N)) euclideanUnitBall volume:=hu1
  have hcu2:IntegrableOn (twistDensity (cartField T γ l0 l r r0 N) (Jcart T γ l0 l r r0 N)) euclideanUnitBall volume:=hu2
  have hcu3:IntegrableOn (bendDensity (cartField T γ l0 l r r0 N) (Jcart T γ l0 l r r0 N)) euclideanUnitBall volume:=hu3
  rw [frankDensityIntegral _ _ k ha hb hc,frankDensityIntegral _ _ k hr1 hr2 hr3,frankDensityIntegral _ _ k hcu1 hcu2 hcu3]
  rw [←integral_sub (frankDensityIntegrable _ _ k ha hb hc) (frankDensityIntegrable _ _ k hr1 hr2 hr3),
    ←integral_sub (frankDensityIntegrable _ _ k hcu1 hcu2 hcu3) (frankDensityIntegrable _ _ k hr1 hr2 hr3)]
  have he:∀ᵐ y∂volume.restrict euclideanUnitBall,
      frankDensity (compressedField T γ l0 l r r0 N s) (compressedGradient T γ l0 l r r0 N s) k y-frankDensity radialCartesian radialGradient k y =
      s^2*frankDifferenceDensity T γ l0 l r r0 N k (s • y):=
    ae_mono Measure.restrict_le_self (compressedFrankDensityAE T γ l0 l r r0 N s k hs0 hT hγ h1 h2 h3 hN)
  rw [integral_congr_ae (show (fun y=>frankDensity (compressedField T γ l0 l r r0 N s) (compressedGradient T γ l0 l r r0 N s) k y-frankDensity radialCartesian radialGradient k y)=ᵐ[volume.restrict euclideanUnitBall] _ from he),integral_const_mul]
  change s^2*(∫ y in euclideanUnitBall,frankDifferenceDensity T γ l0 l r r0 N k (s • y))=s⁻¹*(∫ y in euclideanUnitBall,frankDifferenceDensity T γ l0 l r r0 N k y)
  have hd:IntegrableOn (frankDifferenceDensity T γ l0 l r r0 N k) euclideanUnitBall volume:=
    (frankDensityIntegrable _ _ k hcu1 hcu2 hcu3).sub (frankDensityIntegrable _ _ k hr1 hr2 hr3)
  rw [scaleSupportedIntegral s hs hd (frankDifferenceSupported T γ l0 l r r0 N k)]
  field_simp [hs0.ne']

#print axioms compressedFrankEnergyDifference
end OseenRecovery
