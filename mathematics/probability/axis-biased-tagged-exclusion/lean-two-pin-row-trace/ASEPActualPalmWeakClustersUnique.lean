import ASEPActualPalmCompletedStrongLiftsEnergyEquality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmDegreeRestrictionSub (f g:GlobalCloudL2) (n:ℕ):
    actualCloudDegreeLpRestriction (f-g) n=actualCloudDegreeLpRestriction f n-actualCloudDegreeLpRestriction g n:=by
  apply lp.ext;funext A
  change actualCloudDegreeRestriction (f-g) n A=(actualCloudDegreeLpRestriction f n-actualCloudDegreeLpRestriction g n) A
  rw [lp.coeFn_sub,Pi.sub_apply]
  change actualCloudDegreeRestriction (f-g) n A=actualCloudDegreeRestriction f n A-actualCloudDegreeRestriction g n A
  unfold actualCloudDegreeRestriction
  split_ifs <;> simp

theorem actualPalmWeakClustersUnique (ρ:ℝ)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (lam mu:ℕ→ℝ) (hlam:∀i,0<lam i) (hmu:∀i,0<mu i) (hl:Tendsto lam atTop (𝓝 0)) (hm:Tendsto mu atTop (𝓝 0))
    (u v:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos)
    (hu:∀z:ActualPalmArrowL2,Tendsto (fun i=>inner ℂ z (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam i) (hlam i) source)
        (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam i) (hlam i) source).1)) atTop (𝓝 (inner ℂ z u.1)))
    (hv:∀z:ActualPalmArrowL2,Tendsto (fun i=>inner ℂ z (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (mu i) (hmu i) source)
        (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (mu i) (hmu i) source).1)) atTop (𝓝 (inner ℂ z v.1))):u=v:=by
  obtain ⟨T,hT,hTC⟩:=actualPalmCanonicalReferenceT p
  let χ:=actualPalmCanonicalCutoffProfile
  have hχ:Continuous χ:=by unfold χ actualPalmCanonicalCutoffProfile;exact continuous_const.max (continuous_const.sub continuous_abs)
  have hz:χ 0=1:=by norm_num [χ,actualPalmCanonicalCutoffProfile]
  have hb:∀x,0≤χ x∧χ x≤1:=by intro x;unfold χ actualPalmCanonicalCutoffProfile;exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith [abs_nonneg x])⟩
  have hs:∀t≥1,χ t=0:=by intro t ht;unfold χ actualPalmCanonicalCutoffProfile;rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)]
  let r:=actualVacancyCutoffDelta 1 1
  have hr:∀n,0≤r n:=fun n=>(actualVacancyCutoffDelta_pos 1 1 n).le
  have hrt:∃ N:ℕ,∀n≥N,r n≤1*actualVacancyCutoffDelta 1 1 n:=⟨0,fun n _=>by simp [r]⟩
  have hrh:∀n,1*actualVacancyCutoffDelta 1 1 n≤r n:=fun n=>by simp [r]
  obtain ⟨R,N,J,hR,hJ,hdeg,h0,hCon,hRef,hTrue⟩:=actualPalmCompletedPlateauTrueStrong ρ hρ hρ1 p hp hpos hx hy χ χ hχ.continuousAt hχ.continuousAt hz hz hχ.measurable hχ.measurable 1 1 (by norm_num) (by norm_num) actualPalmCanonicalCutoffProfileLip actualPalmCanonicalCutoffProfileLip hb hb 1 (by norm_num) hs 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) r hr hrt hrh
  let f:=fun j=>J j (u-v)
  let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ χ 1 1 1 ((i+1:ℕ):ℝ) n
  let hP:=fun i n=>actualCutoffTorusSymbol_measurable χ χ hχ.measurable hχ.measurable 1 1 1 ((i+1:ℕ):ℝ) n
  let hPb:=fun i n=>actualCutoffTorusSymbol_bound χ χ hb hb 1 1 1 ((i+1:ℕ):ℝ) n
  obtain ⟨Z,hZpos,hZbound⟩:=actualPalmCompletedResolventCutoffUniformZ T 4 (1/2) ρ 1 1 B hT (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB hρ hρ1 p hp hpos hx hy hTC
  let F:(actualPalmCylinderGraph ρ p).topologicalClosure→L[ℂ] GlobalCloudL2:=(ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2).comp (actualPalmCylinderGraph ρ p).topologicalClosure.subtypeL
  have hZ:∀i (γ:ℝ)(hγ:0<γ),
      let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-(4:ℝ))
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) γ (t (k+1)) (w (k+1)) (1/2) ρ 8 hγ (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (f i).1.1 (k+1)))≤4*ENNReal.ofReal Z:=by
    intro i γ hγ t w ht
    let zz:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) γ (t (k+1)) (w (k+1)) (1/2) ρ 8 hγ (ht (k+1)) (actualPalmTaggedVelocity p)
    let U:=fun k=>actualCloudDegreeLpRestriction (J i u).1.1 (k+1)
    let V:=fun k=>actualCloudDegreeLpRestriction (J i v).1.1 (k+1)
    have hZu:(∑'k,zz k (U k))≤ENNReal.ofReal Z:=hZbound source hDual lam hlam hl u hu (P i) (hP i) (hPb i) (F.comp (J i)) (hJ i) γ hγ
    have hZv:(∑'k,zz k (V k))≤ENNReal.ofReal Z:=hZbound source hDual mu hmu hm v hv (P i) (hP i) (hPb i) (F.comp (J i)) (hJ i) γ hγ
    have he(k:ℕ):actualCloudDegreeLpRestriction (f i).1.1 (k+1)=U k - V k:=by
      unfold f U V;rw [map_sub];change actualCloudDegreeLpRestriction ((J i u).1.1-(J i v).1.1) _=_;exact actualPalmDegreeRestrictionSub _ _ _
    simp_rw [he]
    calc
      _≤∑'k,2*(zz k (U k)+zz k (V k)):=ENNReal.tsum_le_tsum fun k=>actualBallisticZSubBound (k+1) (by omega) γ (t (k+1)) (w (k+1)) (1/2) ρ hγ (ht (k+1)) (by norm_num) _ _ _ (actualCloudDegreeLpHomogeneous _ _) (actualCloudDegreeLpHomogeneous _ _)
      _=2*((∑'k,zz k (U k))+(∑'k,zz k (V k))):=by rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
      _≤_:=by calc
               _≤2*(ENNReal.ofReal Z+ENNReal.ofReal Z):=mul_le_mul_left' (add_le_add hZu hZv) _
               _=4*ENNReal.ofReal Z:=by ring
  let E:=ENNReal.ofReal (‖R (u-v)‖^2)
  have hE:∀j,actualGlobalReferenceExchangeEnergy (f j).1.1≤E:=by
    intro j
    rw [actualPalmGraphWholeReferenceEnergy ρ hρ hρ1 p hp hpos hx hy (f j)]
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hCon j (u-v)))
  have hCylinder:∀(V:Finset Site) (g:GlobalCloudL2), (∀A,¬A⊆V→g A=0)→
      Tendsto (fun j=>inner ℂ g (f j).1.2) atTop (𝓝 (-inner ℂ g (0:GlobalCloudL2))) :=by
    intro V g hG
    have H:=actualPalmCompletedCylinderWeakEquation ρ hρ hρ1 p hp hpos hx hy lam hlam hl B hB source hDual u.1 hu (fun j=>J j u) (hTrue u) V g hG
    have H':=actualPalmCompletedCylinderWeakEquation ρ hρ hρ1 p hp hpos hx hy mu hmu hm B hB source hDual v.1 hv (fun j=>J j v) (hTrue v) V g hG
    have h:∀j,inner ℂ g (f j).1.2=inner ℂ g (J j u).1.2-inner ℂ g (J j v).1.2:=by
      intro j;unfold f;rw [map_sub];change inner ℂ g ((J j u).1.2-(J j v).1.2)=_;rw [inner_sub_right]
    simpa only [sub_self,inner_zero_right,neg_zero] using (H.sub H').congr (fun j=>(h j).symm)
  have H:=actualPalmCompletedStrongLiftsEnergyEquality T 4 (1/2) ρ 1 1 1 B hT (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB hρ hρ1 p hp hpos hx hy hTC χ χ hχ.continuousAt hχ.continuousAt hχ.measurable hχ.measurable hz hz hb hb 1 1 (by norm_num) (by norm_num) actualPalmCanonicalCutoffProfileLip actualPalmCanonicalCutoffProfileLip 1 (by norm_num) hs r hr hrt hrh 0 (u-v) 0 (by simp) f N (fun j=>hdeg j (u-v)) (fun j=>h0 j (u-v)) (R (u-v)) (hRef (u-v)) (hTrue (u-v)) E ENNReal.ofReal_ne_top hE (4*ENNReal.ofReal Z) (by finiteness) hZ hCylinder
  have he:‖(u-v:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos).1‖=0:=by simpa only [Submodule.coe_sub] using (show ‖u.1-v.1‖=0 from by simp at H;nlinarith [norm_nonneg (u.1-v.1)])
  apply Subtype.ext
  exact sub_eq_zero.mp (norm_eq_zero.mp he)
#print axioms actualPalmDegreeRestrictionSub
#print axioms actualPalmWeakClustersUnique
end
end ASEPTwoPin
