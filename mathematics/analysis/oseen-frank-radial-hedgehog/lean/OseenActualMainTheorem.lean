import OseenActualGlobalWeakGradient
import OseenActualClosedFlatBounds
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

-- Integrating each Frank term separately, with actual weak-gradient data J.
def frankEnergy (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (k:Fin 3→ℝ) :=
    k 0*(∫ y in euclideanUnitBall,(divcart (J y))^2)+
    k 1*(∫ y in euclideanUnitBall,(vdot (u y) (curl3 (J y)))^2)+
    k 2*(∫ y in euclideanUnitBall,vdot (cross3 (u y) (curl3 (J y))) (cross3 (u y) (curl3 (J y))))

theorem actualRadialFrankEnergy (k:Fin 3→ℝ) :
    frankEnergy radialCartesian radialGradient k=16*Real.pi*k 0 := by
  have hs:(∫ y in euclideanUnitBall,(divcart (radialGradient y))^2)=16*Real.pi := by
    rw [←radialPenaltyIntegral]
    apply integral_congr_ae
    filter_upwards [nonzeroAEBall] with y hy
    rw [radialDivergence y (ballRadiusPositive y hy).ne']
    unfold radialPenalty; ring
  have ht:(∫ y in euclideanUnitBall,(vdot (radialCartesian y) (curl3 (radialGradient y)))^2)=0 := by
    rw [←integral_zero (α:=Vec3) (μ:=volume.restrict euclideanUnitBall) (G:=ℝ)]
    apply integral_congr_ae
    filter_upwards [nonzeroAEBall] with y hy
    rw [radialCurl y (ballRadiusPositive y hy).ne']
    simp [vdot]
  have hb:(∫ y in euclideanUnitBall,vdot (cross3 (radialCartesian y) (curl3 (radialGradient y))) (cross3 (radialCartesian y) (curl3 (radialGradient y))))=0 := by
    rw [←integral_zero (α:=Vec3) (μ:=volume.restrict euclideanUnitBall) (G:=ℝ)]
    apply integral_congr_ae
    filter_upwards [nonzeroAEBall] with y hy
    rw [radialCurl y (ballRadiusPositive y hy).ne']
    simp [vdot,cross3]
  unfold frankEnergy
  rw [hs,ht,hb]
  ring

theorem actualFrankDifference (T γ l0 l r r0 N:ℝ) (k:Fin 3→ℝ) :
    frankEnergy (cartField T γ l0 l r r0 N) (Jcart T γ l0 l r r0 N) k-
      frankEnergy radialCartesian radialGradient k =
    OFDifference (actualSplayIntegral T γ l0 l r r0 N-16*Real.pi) (actualTwistIntegral T γ l0 l r r0 N) (actualBendIntegral T γ l0 l r r0 N) k := by
  rw [actualRadialFrankEnergy]
  unfold frankEnergy OFDifference actualSplayIntegral actualTwistIntegral actualBendIntegral actualSplayDensity actualTwistDensity actualBendDensity
  ring

theorem actualFiniteStrictH1Competitor :
    ∃ (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ),
      H1Data u J ∧
      (∀ᵐ y ∂volume.restrict euclideanUnitBall,vdot (u y) (u y)=1) ∧
      (∀ y:Vec3,y≠0→ContinuousAt u y) ∧
      (∀ y:Vec3,radius y=1→u y=y) ∧
      frankEnergy u J ![1,0,8]<16*Real.pi ∧
      IsOpen {k:Fin 3→ℝ | (∀ i,0<k i) ∧ 0<stabilityMargin k ∧ frankEnergy u J k<frankEnergy radialCartesian radialGradient k} ∧
      ({k:Fin 3→ℝ | (∀ i,0<k i) ∧ 0<stabilityMargin k ∧ frankEnergy u J k<frankEnergy radialCartesian radialGradient k}).Nonempty := by
  obtain ⟨T,γ,l0,l,r,r0,n,hT,hγ,hp0,h1,h2,h3,hp1,hn,hE⟩:=closedSphericalNegativeCompetitor
  have hN:2≤(n:ℝ):=by exact_mod_cast hn
  refine ⟨cartField T γ l0 l r r0 n,Jcart T γ l0 l r r0 n,
    actualH1 T γ l0 l r r0 n hT hγ hp0 h1 h2 h3 hp1 hN,
    actualFieldUnitAE T γ l0 l r r0 n hT hγ h1 h2 h3 hN,
    fun y hy=>cartFieldContinuousAt T γ l0 l r r0 n y hT hγ hp0 h1 h2 h3 hp1 (ballRadiusPositive y hy),
    fun y hy=>cartFieldTrace T γ l0 l r r0 n y hy,?_,?_⟩
  · have h:=actualEnergySplit T γ l0 l r r0 n hT hγ hp0 h1 h2 h3 hp1 hN
    change _=16*Real.pi+2*Real.pi*_ at h
    have hh : frankEnergy (cartField T γ l0 l r r0 n) (Jcart T γ l0 l r r0 n) ![1,0,8] =
      actualSplayIntegral T γ l0 l r r0 n+8*actualBendIntegral T γ l0 l r r0 n := by
      unfold frankEnergy actualSplayIntegral actualBendIntegral actualSplayDensity actualBendDensity
      simp only [show (![1,0,8] : Fin 3→ℝ) 0=1 by rfl,show (![1,0,8] : Fin 3→ℝ) 1=0 by rfl,show (![1,0,8] : Fin 3→ℝ) 2=8 by rfl,one_mul,zero_mul,add_zero]
    rw [hh,h]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) hE)
  · have he : {k:Fin 3→ℝ | (∀ i,0<k i) ∧ 0<stabilityMargin k ∧
      frankEnergy (cartField T γ l0 l r r0 n) (Jcart T γ l0 l r r0 n) k<frankEnergy radialCartesian radialGradient k} =
        stableLoweringRegion (actualSplayIntegral T γ l0 l r r0 n-16*Real.pi) (actualTwistIntegral T γ l0 l r r0 n) (actualBendIntegral T γ l0 l r r0 n) := by
      ext k
      simp only [mem_setOf_eq,stableLoweringRegion]
      rw [←actualFrankDifference T γ l0 l r r0 n k,sub_neg]
    rw [he]
    exact actualOpenFrankLowering T γ l0 l r r0 n hT hγ hp0 h1 h2 h3 hp1 hN hE

-- The cited Cohen--Taylor/Kinderlehrer--Ou criterion is a separate variational
-- theorem, not claimed as newly proved by this construction.
theorem actualStrictStableNonminimalConditional (LinearStable: (Fin 3→ℝ)→Prop)
    (criterion:∀ k:Fin 3→ℝ,(∀ i,0<k i)→0<stabilityMargin k→LinearStable k) :
    ∃ (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (U:Set (Fin 3→ℝ)),
      H1Data u J ∧ (∀ y:Vec3,radius y=1→u y=y) ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ k∈U,LinearStable k ∧ frankEnergy u J k<frankEnergy radialCartesian radialGradient k := by
  obtain ⟨u,J,hu,_,_,ht,_,ho,hn⟩:=actualFiniteStrictH1Competitor
  refine ⟨u,J,_,hu,ht,ho,hn,?_⟩
  intro k hk
  exact ⟨criterion k hk.1 hk.2.1,hk.2.2⟩

#print axioms actualRadialFrankEnergy
#print axioms actualFiniteStrictH1Competitor
#print axioms actualStrictStableNonminimalConditional
end OseenRecovery
