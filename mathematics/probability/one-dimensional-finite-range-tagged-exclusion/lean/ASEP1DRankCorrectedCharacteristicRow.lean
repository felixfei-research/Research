import ASEP1DRankCorrectedIncrementBracket
import ASEPFiniteRangeMarkedCorrectedCharacteristicRow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankCorrectedCylinder_characteristicRow (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1)
    (Cbr:ℝ) (hCbr:0≤Cbr)
    (hBound:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀u v:NNReal,u≤v→
      let B:=markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF)
      0≤B v a-B u a∧B v a-B u a≤Cbr*((v:ℝ)-(u:ℝ)))
    (N:ℕ→ℕ) (τ:ℕ→ℕ→NNReal) (hτ:∀m,Monotone (τ m)) (hunit:∀m j,j<N m→τ m (j+1)-τ m j≤1)
    (s:ℕ→ℝ) (hs:∀m,0≤s m) (K:ℝ) (hK:0≤K) (Q:ℝ) (hQ:Q≤K)
    (hScale:∀m,(s m)^2*Cbr/2≤1) (hSumBound:∀m,(s m)^2*(N m:ℝ)*Cbr/2≤K)
    (hL3:Tendsto (fun m=>(N m:ℝ)*(s m)^3) atTop (𝓝 0))
    (hL4:Tendsto (fun m=>(N m:ℝ)*(s m)^4) atTop (𝓝 0))
    (hBracket:Tendsto (fun m=>∫a,|(s m)^2/2*(markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF) (τ m (N m)) a-
      markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF) (τ m 0) a)-Q| ∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 0)):
    Tendsto (fun m=>∫a,asepCharacteristicPhase (s m*(actualRankCorrectedCylinderMartingale S ρ p hp R F (τ m (N m)) a-
      actualRankCorrectedCylinderMartingale S ρ p hp R F (τ m 0) a)) ∂pathLaw S ρ hρ hρ1 p hp)
      atTop (𝓝 (Real.exp (-Q):ℂ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
  let G:=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF
  let B:=markedLineCylinderAdaptedIntegral S G
  obtain ⟨C,hC,hMom⟩:=rankCorrectedCylinder_unitMoments ρ hρ hρ1 S hS p hp hpos R L hR hL hZ F hF
  let L':=Cbr/2
  have hL':0≤L':=by unfold L';positivity
  let x:=fun m j a=>s m*(M (τ m (j+1)) a-M (τ m j) a)
  let d:=fun m j a=>(s m)^2/2*(B (τ m (j+1)) a-B (τ m j) a)
  let past:=fun m j=>asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ m j)
  have hpast:∀m j,past m j≤(inferInstance:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):=fun m j=>asepFiniteRangeMarkedNaturalPastLE (embeddedSupport S) _
  have hmono:∀m,Monotone (past m):=fun m=> (asepFiniteRangeMarkedNaturalPastMono (embeddedSupport S)).comp (hτ m)
  have hM:=actualRankCorrectedCylinderMartingale_natural S hS ρ hρ hρ1 p hp hpos R F
  have hL2(t:NNReal):MemLp (M t) 2 μ:=actualRankCorrectedCylinderMartingale_memLp S hS ρ hρ hρ1 p hp hpos R F t
  have hBx(t:NNReal):@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (B t):=markedLineCylinderAdaptedIntegral_adapted S G t
  have hB(t:NNReal):Integrable (B t) μ:=by
    apply (lineCylinderInterval_integrable true S ρ hρ hρ1 p hp G 0 t (zero_le _)).congr
    filter_upwards [markedLineCylinderAdaptedIntegral_exactAllAE S ρ hρ hρ1 p hp G] with a ha
    exact (ha t).symm
  have hxM:∀m j,@StronglyMeasurable _ ℝ _ (past m (j+1)) (x m j):=fun m j=>stronglyMeasurable_const.mul ((hM.1 _).sub ((hM.1 _).mono (hmono m (Nat.le_succ _))))
  have hdM:∀m j,@StronglyMeasurable _ ℝ _ (past m (j+1)) (d m j):=fun m j=>stronglyMeasurable_const.mul ((hBx _).sub ((hBx _).mono (hmono m (Nat.le_succ _))))
  have hxI:∀m j,Integrable (x m j) μ:=fun m j=>((hM.2.1 _).sub (hM.2.1 _)).const_mul _
  have hdI:∀m j,Integrable (d m j) μ:=fun m j=>((hB _).sub (hB _)).const_mul _
  have hx2:∀m j,Integrable (fun a=>(x m j a)^2) μ:=fun m j=>
    (memLp_two_iff_integrable_sq (hxI m j).aestronglyMeasurable).mp (((hL2 _).sub (hL2 _)).const_mul _)
  have hdb:∀m j,j<N m→∀ᵐa∂μ,0≤d m j a∧d m j a≤L'*(s m)^2:=by
    intro m j hj
    filter_upwards [hBound] with a ha
    have H:=ha (τ m j) (τ m (j+1)) (hτ m (Nat.le_succ j))
    dsimp only at H
    have hu:((τ m (j+1):ℝ)-(τ m j:ℝ))≤1:=by rw [←NNReal.coe_sub (hτ m (Nat.le_succ j))];exact_mod_cast hunit m j hj
    have H2:B (τ m (j+1)) a-B (τ m j) a≤Cbr:=H.2.trans (by simpa using mul_le_mul_of_nonneg_left hu hCbr)
    change 0≤d m j a∧d m j a≤_
    unfold d L'
    exact ⟨mul_nonneg (by positivity) H.1,(mul_le_mul_of_nonneg_left H2 (by positivity)).trans_eq (by ring)⟩
  have hxmom (m j:ℕ) (hj:j<N m) (r:ℕ) (hr:r≤4):
      Integrable (fun a=>|x m j a|^r) μ∧(∫a,|x m j a|^r ∂μ)≤C*(s m)^r:=by
    have H:=hMom (τ m j) (τ m (j+1)) (hτ m (Nat.le_succ j)) (hunit m j hj) r hr
    dsimp only at H
    simp_rw [x,abs_mul,abs_of_nonneg (hs m),mul_pow]
    refine ⟨H.1.const_mul _,?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left H.2 (pow_nonneg (hs m) r)).trans_eq (mul_comm _ _)
  have herr:∀m j,j<N m→Integrable (fun a=>4*|x m j a|^3+4*d m j a*|x m j a|+(d m j a)^2) μ:=fun m j hj=>
    (asepGenericCompensatedMomentBound μ (x m j) (d m j) C L' (s m) hC hL' (hs m) (by simpa using (hxmom m j hj 1 (by decide)).1)
      (hxmom m j hj 3 (by decide)).1 (hdI m j).aestronglyMeasurable (hdb m j hj) (by simpa using (hxmom m j hj 1 (by decide)).2)
      (hxmom m j hj 3 (by decide)).2).1
  have hsmall:∀m j,j<N m→∀ᵐa∂μ,0≤d m j a∧d m j a≤1:=fun m j hj=>(hdb m j hj).mono fun a ha=>⟨ha.1,ha.2.trans (by unfold L';convert hScale m using 1 <;> ring)⟩
  have hMean:∀m j,j<N m→∀A:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)),@MeasurableSet _ (past m j) A→∫a in A,x m j a ∂μ=0:=by
    intro m j hj A hA
    unfold x
    rw [integral_const_mul,integral_sub (hM.2.1 _).integrableOn (hM.2.1 _).integrableOn,hM.2.2 _ _ (hτ m (Nat.le_succ j)) A hA,sub_self,mul_zero]
  have hVar:∀m j,j<N m→∀A:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)),@MeasurableSet _ (past m j) A→∫a in A,d m j a-(x m j a)^2/2 ∂μ=0:=by
    intro m j hj A hA
    have H:=rankCorrectedCylinder_incrementCancellation ρ hρ hρ1 S hS p hp hpos R L hR hL hZ F hF (τ m j) (τ m (j+1)) (hτ m (Nat.le_succ j)) A hA
    dsimp only at H
    change (∫a in A,(M (τ m (j+1)) a-M (τ m j) a)^2-(B (τ m (j+1)) a-B (τ m j) a) ∂μ)=0 at H
    have he:∀a,d m j a-(x m j a)^2/2= -((s m)^2/2)*((M (τ m (j+1)) a-M (τ m j) a)^2-(B (τ m (j+1)) a-B (τ m j) a)):=by intro a;unfold d x;ring
    simp_rw [he]
    rw [integral_const_mul,H,mul_zero]
  have hF:∀m j,j≤N m→@StronglyMeasurable _ ℂ _ (past m j) (asepCompensatedCharacteristicRow (x m) (d m) j):=fun m j _=>
    asepGenericCompensatedRowMeasurable (past m) (hmono m) (x m) (d m) j (fun i _=>hxM m i) (fun i _=>hdM m i)
  have hSum:∀m j,j≤N m→∀ᵐa∂μ,∑i∈Finset.range j,d m i a≤K:=by
    intro m j hj
    have H:∀ᵐa∂μ,∀i∈Finset.range j,d m i a≤L'*(s m)^2:=by
      rw [ae_all_iff]
      intro i
      by_cases hi:i∈Finset.range j
      · exact (hdb m i ((Finset.mem_range.mp hi).trans_le hj)).mono fun a ha _=>ha.2
      · exact Eventually.of_forall fun a h=>False.elim (hi h)
    filter_upwards [H] with a ha
    calc
      _≤∑i∈Finset.range j,L'*(s m)^2:=Finset.sum_le_sum ha
      _=(j:ℝ)*(L'*(s m)^2):=by simp [nsmul_eq_mul]
      _≤(N m:ℝ)*(L'*(s m)^2):=mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      _≤K:=by unfold L';convert hSumBound m using 1 <;> ring
  have hxs(m:ℕ)(j:ℕ)(a:_):∑i∈Finset.range j,x m i a=s m*(M (τ m j) a-M (τ m 0) a):=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [Finset.sum_range_succ,ih];unfold x;ring
  have hds(m:ℕ)(j:ℕ)(a:_):∑i∈Finset.range j,d m i a=(s m)^2/2*(B (τ m j) a-B (τ m 0) a):=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [Finset.sum_range_succ,ih];unfold d;ring
  have hχ(m:ℕ):AEStronglyMeasurable (fun a=>asepCharacteristicPhase (∑j∈Finset.range (N m),x m j a)) μ:=by
    simp_rw [hxs]
    exact asepCharacteristicPhaseContinuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul ((hM.2.1 _).aestronglyMeasurable.sub (hM.2.1 _).aestronglyMeasurable))
  have hq(m:ℕ):AEStronglyMeasurable (fun a=>∑j∈Finset.range (N m),d m j a) μ:=by
    simp_rw [hds]
    exact aestronglyMeasurable_const.mul ((hB _).aestronglyMeasurable.sub (hB _).aestronglyMeasurable)
  have hE(m:ℕ):Integrable (fun a=>|(∑j∈Finset.range (N m),d m j a)-Q|) μ:=by
    simp_rw [hds]
    exact ((((hB _).sub (hB _)).const_mul _).sub (integrable_const _)).norm
  have hError:=asepGenericCompensatedRowMomentLimit μ x d N C L' s hC hL' hs
    (fun m j hj=>by simpa using (hxmom m j hj 1 (by decide)).1)
    (fun m j hj=>(hxmom m j hj 3 (by decide)).1)
    (fun m j _=>(hdI m j).aestronglyMeasurable) hdb
    (fun m j hj=>by simpa using (hxmom m j hj 1 (by decide)).2)
    (fun m j hj=>(hxmom m j hj 3 (by decide)).2) hL3 hL4
  have HH:=asepGenericCompensatedCharacteristicLimit μ x d N K Q hQ hK past hpast (fun m j _=>hxI m j) (fun m j _=>hdI m j)
    (fun m j _=>hx2 m j) herr hsmall hMean hVar hF hSum hχ hq hE hError (by simpa only [hds] using hBracket)
  simpa only [hxs] using HH

#print axioms rankCorrectedCylinder_characteristicRow
end
end ASEP1D
