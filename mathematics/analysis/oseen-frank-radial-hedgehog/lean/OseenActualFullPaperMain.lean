import OseenActualFullStability
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability
open OseenRecovery

theorem compressed_admissible (T γ l0 l r r0 N s:ℝ)
    (hs:1<s) (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N):
    Admissible (compressedField T γ l0 l r r0 N s) (compressedGradient T γ l0 l r r0 N s) ∧
    (∀ x:V,x≠0→ContinuousAt (compressedField T γ l0 l r r0 N s) x) ∧
    (∀ x:V,radius x=1→compressedField T γ l0 l r r0 N s x=x) := by
  have hs0:0<s:=by linarith
  refine ⟨⟨compressedH1 T γ l0 l r r0 N s hs0 hT hγ hp0 h1 h2 h3 hp1 hN,
    compressedFieldUnitAE T γ l0 l r r0 N s hs0 hT hγ h1 h2 h3 hN,
    compressed_actual_zero_trace T γ l0 l r r0 N s hs hT hγ hp0 h1 h2 h3 hp1 hN⟩,?_,compressedTrace T γ l0 l r r0 N s hs.le⟩
  intro x hx
  have hne:s • x≠0:=smul_ne_zero hs0.ne' hx
  exact (cartFieldContinuousAt T γ l0 l r r0 N (s • x) hT hγ hp0 h1 h2 h3 hp1 (ballRadiusPositive _ hne)).comp (by fun_prop)

theorem exact_original_paper_main :
    ∃ (u:V→V) (J:V→M) (U:Set V),
      Admissible u J ∧ (∀ x:V,x≠0→ContinuousAt u x) ∧ (∀ x:V,radius x=1→u x=x) ∧
      frankEnergy u J ![1,0,8]<16*Real.pi ∧
      (∃ δ>0,∀ κ:ℝ,0<κ→κ<δ→frankEnergy u J ![1,κ,8]<16*Real.pi) ∧
      IsOpen U ∧ U.Nonempty ∧
      ∀ k∈U,(∀ i,0<k i) ∧ 0<stabilityMargin k ∧ StrictLinearStable k ∧
        frankEnergy u J k<frankEnergy radialCartesian radialGradient k ∧
        ∀ η>0,∃ (w:V→V) (L:V→M),
          Admissible w L ∧ (∀ x:V,x≠0→ContinuousAt w x) ∧
          (∀ x:V,radius x=1→w x=x) ∧
          h1SquaredDistance w radialCartesian L radialGradient<η ∧
          frankEnergy w L k<frankEnergy radialCartesian radialGradient k := by
  obtain ⟨T,γ,l0,l,r,r0,n,hT,hγ,hp0,h1,h2,h3,hp1,hn,hE⟩:=closedSphericalNegativeCompetitor
  have hN:2≤(n:ℝ):=by exact_mod_cast hn
  let S:=actualSplayIntegral T γ l0 l r r0 n-16*Real.pi
  let Q:=actualTwistIntegral T γ l0 l r r0 n
  let B:=actualBendIntegral T γ l0 l r r0 n
  let U:=stableLoweringRegion S Q B
  obtain ⟨ho,hne⟩:=actualOpenFrankLowering T γ l0 l r r0 n hT hγ hp0 h1 h2 h3 hp1 hN hE
  have hq:0≤Q:=integral_nonneg (fun y=>sq_nonneg _)
  have hneg:S+8*B<0 := by
    have he:=actualEnergySplit T γ l0 l r r0 n hT hγ hp0 h1 h2 h3 hp1 hN
    dsimp [S,B]
    nlinarith only [he,mul_neg_of_pos_of_neg (by positivity : 0<2*Real.pi) hE]
  let u:=compressedField T γ l0 l r r0 n 2
  let J:=compressedGradient T γ l0 l r r0 n 2
  have hs:1<(2:ℝ):=by norm_num
  obtain ⟨had,hcont,htrace⟩:=compressed_admissible T γ l0 l r r0 n 2 hs hT hγ hp0 h1 h2 h3 hp1 hN
  have hD(s:ℝ)(hs:1≤s)(k:V):
      frankEnergy (compressedField T γ l0 l r r0 n s) (compressedGradient T γ l0 l r r0 n s) k-
        frankEnergy radialCartesian radialGradient k=s⁻¹*OFDifference S Q B k := by
    rw [←actualFrankDifference T γ l0 l r r0 n k]
    exact compressedFrankEnergyDifference T γ l0 l r r0 n s k hs hT hγ hp0 h1 h2 h3 hp1 hN
  have hlower(s:ℝ)(hs:1≤s)(k:V)(hk:OFDifference S Q B k<0):
      frankEnergy (compressedField T γ l0 l r r0 n s) (compressedGradient T γ l0 l r r0 n s) k<
        frankEnergy radialCartesian radialGradient k := by
    have hsn:0<s:=by linarith
    have hh:=mul_neg_of_pos_of_neg (inv_pos.mpr hsn) hk
    rw [←hD s hs k] at hh
    linarith
  refine ⟨u,J,U,had,hcont,htrace,?_,?_,ho,hne,?_⟩
  · have hk:OFDifference S Q B ![1,0,8]<0:=by simp [OFDifference,hneg]
    have hh:=hlower 2 hs.le _ hk
    rw [actualRadialFrankEnergy] at hh
    simpa using hh
  · let δ:=-(S+8*B)/(Q+1)
    have hδ:0<δ:=div_pos (by linarith) (by linarith)
    refine ⟨δ,hδ,?_⟩
    intro κ hκ hκδ
    have hden:0<Q+1:=by linarith
    have hh:κ*(Q+1)< -(S+8*B):=(lt_div_iff₀ hden).mp hκδ
    have hk:OFDifference S Q B ![1,κ,8]<0:=by
      change 1*S+κ*Q+8*B<0
      nlinarith only [hh,hκ]
    have he:=hlower 2 hs.le _ hk
    rw [actualRadialFrankEnergy] at he
    simpa using he
  · intro k hk
    have hpos:∀ i,0<k i:=hk.1
    have hm:0<stabilityMargin k:=hk.2.1
    have hlow:OFDifference S Q B k<0:=hk.2.2
    refine ⟨hpos,hm,actual_full_linear_stability k hpos hm,hlower 2 hs.le k hlow,?_⟩
    intro η hη
    have hdist:=compressedDistanceTendsto T γ l0 l r r0 n hT hγ hp0 h1 h2 h3 hp1 hN
    have hh : ∀ᶠ s in atTop, h1SquaredDistance (compressedField T γ l0 l r r0 n s) radialCartesian (compressedGradient T γ l0 l r r0 n s) radialGradient<η := hdist.eventually (Iio_mem_nhds hη)
    obtain ⟨s,hs',hd⟩:=((eventually_ge_atTop (2:ℝ)).and hh).exists
    have hs1:1<s:=by linarith
    obtain ⟨ha,hc,ht⟩:=compressed_admissible T γ l0 l r r0 n s hs1 hT hγ hp0 h1 h2 h3 hp1 hN
    exact ⟨_,_,ha,hc,ht,hd,hlower s hs1.le k hlow⟩

#print axioms exact_original_paper_main
end OseenStability
