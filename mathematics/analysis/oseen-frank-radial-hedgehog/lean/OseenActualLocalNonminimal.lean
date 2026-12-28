import OseenActualCompressedDistance
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

theorem compressedDistanceTendsto (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    Tendsto (fun s:ℝ=>h1SquaredDistance (compressedField T γ l0 l r r0 N s) radialCartesian (compressedGradient T γ l0 l r r0 N s) radialGradient) atTop (nhds 0) := by
  let a:=∫ y in euclideanUnitBall,fieldDistanceDensity (cartField T γ l0 l r r0 N) radialCartesian y
  let b:=∫ y in euclideanUnitBall,gradientDistanceDensity (Jcart T γ l0 l r r0 N) radialGradient y
  have hi:Tendsto (fun s:ℝ=>s⁻¹) atTop (nhds 0):=tendsto_inv_atTop_zero
  have h3':Tendsto (fun s:ℝ=>(s^3)⁻¹) atTop (nhds 0):=by simpa only [inv_pow,zero_pow (by decide : (3:ℕ)≠0)] using hi.pow 3
  have ht:Tendsto (fun s:ℝ=>(s^3)⁻¹*a+s⁻¹*b) atTop (nhds 0):=by simpa using (h3'.mul_const a).add (hi.mul_const b)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  exact (compressedDistanceExact T γ l0 l r r0 N s hs hT hγ hp0 h1 h2 h3 hp1 hN).symm

theorem actualStrictLoweringArbitrarilyClose :
    ∃ U:Set (Fin 3→ℝ), IsOpen U ∧ U.Nonempty ∧
      (∀ k∈U,(∀ i,0<k i) ∧ 0<stabilityMargin k) ∧
      ∀ k∈U,∀ η>0, ∃ (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ),
        H1Data u J ∧ (∀ᵐ y∂volume.restrict euclideanUnitBall,vdot (u y) (u y)=1) ∧
        (∀ y:Vec3,y≠0→ContinuousAt u y) ∧ (∀ y:Vec3,radius y=1→u y=y) ∧
        h1SquaredDistance u radialCartesian J radialGradient<η ∧
        frankEnergy u J k<frankEnergy radialCartesian radialGradient k := by
  obtain ⟨T,γ,l0,l,r,r0,n,hT,hγ,hp0,h1,h2,h3,hp1,hn,hE⟩:=closedSphericalNegativeCompetitor
  have hN:2≤(n:ℝ):=by exact_mod_cast hn
  obtain ⟨ho,hne⟩:=actualOpenFrankLowering T γ l0 l r r0 n hT hγ hp0 h1 h2 h3 hp1 hN hE
  refine ⟨_,ho,hne,fun k hk=>⟨hk.1,hk.2.1⟩,?_⟩
  intro k hk η hη
  have hdist:=compressedDistanceTendsto T γ l0 l r r0 n hT hγ hp0 h1 h2 h3 hp1 hN
  have hh : ∀ᶠ s in atTop, h1SquaredDistance (compressedField T γ l0 l r r0 n s) radialCartesian (compressedGradient T γ l0 l r r0 n s) radialGradient<η := hdist.eventually (Iio_mem_nhds hη)
  obtain ⟨s,hs,hd⟩:=((eventually_ge_atTop (1:ℝ)).and hh).exists
  have hs0:0<s:=by linarith
  have hless:=hk.2.2
  rw [←actualFrankDifference T γ l0 l r r0 n k] at hless
  have hcompressed:=compressedFrankEnergyDifference T γ l0 l r r0 n s k hs hT hγ hp0 h1 h2 h3 hp1 hN
  refine ⟨compressedField T γ l0 l r r0 n s,compressedGradient T γ l0 l r r0 n s,
    compressedH1 T γ l0 l r r0 n s hs0 hT hγ hp0 h1 h2 h3 hp1 hN,
    compressedFieldUnitAE T γ l0 l r r0 n s hs0 hT hγ h1 h2 h3 hN,
    ?_,compressedTrace T γ l0 l r r0 n s hs,hd,?_⟩
  · intro y hy
    have hne:s • y≠0:=smul_ne_zero hs0.ne' hy
    exact (cartFieldContinuousAt T γ l0 l r r0 n (s • y) hT hγ hp0 h1 h2 h3 hp1 (ballRadiusPositive _ hne)).comp (by fun_prop)
  · have hm:=mul_neg_of_pos_of_neg (inv_pos.mpr hs0) hless
    linarith only [hcompressed,hm]

#print axioms compressedDistanceTendsto
#print axioms actualStrictLoweringArbitrarilyClose
end OseenRecovery
