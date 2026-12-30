import ASEPFiniteRangeMarkedTaggedKVVectorNondegenerateFCLTCovarianceData
import ASEPFiniteRangeMarkedTaggedKVVectorStrictMomentBracket
import ASEPFiniteRangeMarkedTwoAxisJointCharacteristic
import ASEPGenericTwoAxisCharacteristicTransfer
import ASEPGenericRealScalePhysicalEndpoint
import ASEPGenericEndpointCharacteristicTransfer
import ASEPFiniteRangeMarkedMartingaleGridEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangeActualMarkedPhysicalJointCharacteristicRealCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D)
    (hSym:∀z,-z∈D↔z∈D) (p:ASEPFiniteRangePositiveRate D)
    (R0:ℝ) (hR0:∀k,|asepFiniteRangeRateMean D p.rate k|/2<R0) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hform:let c:=asepFiniteRangeMatchedRateData D hU p.rate R0 hR0
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hsector:let c:=asepFiniteRangeMatchedRateData D hU p.rate R0 hR0
      let d:=asepFiniteRangeMatchedDifference D hU p.rate R0 hR0
      let r:=asepFiniteRangeCushionRateData D hU d
      let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg R0 hR0)
      ∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖)
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0)
    (i j:{z:Site // z∈D}) (hi:0<p.rate i.val) (hj:0<p.rate j.val)
    (hd:i.val.1*j.val.2-i.val.2*j.val.1≠0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
    let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0
    let G:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1
    ∃u v:ASEPFiniteRangeArrowL2 D,
      let U:=asepFiniteRangeRawTagArrowField ρ D p.rate 0+u
      let Z:=asepFiniteRangeRawTagArrowField ρ D p.rate 1+v
      (∀a b:ℝ,a≠0∨b≠0→0<a^2*‖U‖^2+2*a*b*(inner ℂ U Z).re+b^2*‖Z‖^2)∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(F T a)^2 ∂μ)) atTop (𝓝 (‖U‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(G T a)^2 ∂μ)) atTop (𝓝 (‖Z‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,F T a*G T a ∂μ)) atTop (𝓝 (inner ℂ U Z).re))∧
      (∀m:ℕ,∀a b:ℕ→ℝ,∀w:ℕ→NNReal,(∀i,w i≤1)→
        let T:=fun i=>∑j∈Finset.range i,w j
        Tendsto (fun n:ℝ=>∫z,asepCharacteristicPhase (n⁻¹*(∑i∈Finset.range m,
          (a i*(F ((n^2).toNNReal*T (i+1)) z-F ((n^2).toNNReal*T i) z)+
           b i*(G ((n^2).toNNReal*T (i+1)) z-G ((n^2).toNNReal*T i) z)))) ∂μ) atTop
          (𝓝 (Real.exp (-(∑i∈Finset.range m,(w i:ℝ)*‖(a i:ℂ)•U+(b i:ℂ)•Z‖^2)/2):ℂ))) :=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p.rate p.nonneg
  obtain ⟨V,g,hg,r,rB,u,hRg,hGradU,hML,hM,hBAd,hr,hrB,hXL,hX,hXB,hBp,hBS,hXLin,hXCad,hXE2,hXP⟩:=
    asepFiniteRangeActualMarkedTaggedKVFunctionalMomentData ρ hρ hρ1 D hD hU hSym p R0 hR0 K C hK hC hform hsector hv 0
  obtain ⟨W,h,hh,s,sB,v,hRh,hGradV,hNL,hN,hCAd,hs,hsB,hYL,hY,hYC,hCp,hCS,hYLin,hYCad,hYE2,hYP⟩:=
    asepFiniteRangeActualMarkedTaggedKVFunctionalMomentData ρ hρ hρ1 D hD hU hSym p R0 hR0 K C hK hC hform hsector hv 1
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
  let N:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate W h s
  let X:=fun t z=>asepFiniteRangeMarkedAxisRawMartingale D p.rate 0 t z+M t z
  let Y:=fun t z=>asepFiniteRangeMarkedAxisRawMartingale D p.rate 1 t z+N t z
  let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0
  let G:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1
  refine ⟨u,v,?_,?_,?_⟩
  · intro a b hab
    exact asepFiniteRangeCovariancePositiveSpanning ρ hρ hρ1 D hD p.rate p.nonneg p.positive
      (fun n=>asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))
      (fun n=>asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (W n) (h n) (hh n))
      u v hGradU hGradV i j hi hj hd a b hab
  · let U:=asepFiniteRangeRawTagArrowField ρ D p.rate 0+u
    let Z:=asepFiniteRangeRawTagArrowField ρ D p.rate 1+v
    have hMom(T:NNReal):(∫a,(X T a)^2 ∂μ)=(T:ℝ)*‖U‖^2∧
        (∫a,(Y T a)^2 ∂μ)=(T:ℝ)*‖Z‖^2∧(∫a,X T a*Y T a ∂μ)=(T:ℝ)*(inner ℂ U Z).re:=by
      obtain ⟨hm,hMLT⟩:=hML T
      obtain ⟨hn,hNLT⟩:=hNL T
      have Hx:=asepFiniteRangeMarkedCorrectedLimitCrossMoment D hD ρ hρ hρ1 p.rate p.nonneg p.positive 0 0 V V g g hg hg hRg hRg u u hGradU hGradU T (M T) (M T) hm hm hMLT hMLT
      have Hy:=asepFiniteRangeMarkedCorrectedLimitCrossMoment D hD ρ hρ hρ1 p.rate p.nonneg p.positive 1 1 W W h h hh hh hRh hRh v v hGradV hGradV T (N T) (N T) hn hn hNLT hNLT
      have Hxy:=asepFiniteRangeMarkedCorrectedLimitCrossMoment D hD ρ hρ hρ1 p.rate p.nonneg p.positive 0 1 V W g h hg hh hRg hRh u v hGradU hGradV T (M T) (N T) hm hn hMLT hNLT
      rw [inner_self_eq_norm_sq_to_K] at Hx Hy
      simp only [←Complex.ofReal_pow,Complex.ofReal_re] at Hx Hy
      exact ⟨by simpa [X,pow_two] using Hx,by simpa [Y,pow_two] using Hy,Hxy⟩
    have hP:=asepFiniteRangeMarkedCenteredDisplacementL2 D hD ρ hρ hρ1 p.rate p.nonneg 0
    have hQ:=asepFiniteRangeMarkedCenteredDisplacementL2 D hD ρ hρ hρ1 p.rate p.nonneg 1
    have hPX:=actualPalmRealL2CovarianceTransfer μ F F X X hP hP hXL hXL
      (‖U‖^2) (‖U‖^2) (‖U‖^2) (sq_nonneg _) (sq_nonneg _) (fun T=>(hMom T).1) (fun T=>(hMom T).1)
      (fun T=>by simpa [pow_two] using (hMom T).1) hXE2 hXE2
    have hQY:=actualPalmRealL2CovarianceTransfer μ G G Y Y hQ hQ hYL hYL
      (‖Z‖^2) (‖Z‖^2) (‖Z‖^2) (sq_nonneg _) (sq_nonneg _) (fun T=>(hMom T).2.1) (fun T=>(hMom T).2.1)
      (fun T=>by simpa [pow_two] using (hMom T).2.1) hYE2 hYE2
    have hPQ:=actualPalmRealL2CovarianceTransfer μ F G X Y hP hQ hXL hYL
      (‖U‖^2) (‖Z‖^2) (inner ℂ U Z).re (sq_nonneg _) (sq_nonneg _) (fun T=>(hMom T).1) (fun T=>(hMom T).2.1)
      (fun T=>(hMom T).2.2) hXE2 hYE2
    exact ⟨by simpa [pow_two] using hPX,by simpa [pow_two] using hQY,hPQ⟩
  · intro m a b w hw
    let T:=fun i=>∑j∈Finset.range i,w j
    let sel:=fun i:ℕ=>(⟨min i m,Nat.lt_succ_of_le (min_le_right i m)⟩:Fin (m+1))
    have hSel:∀i∈Finset.range m,(sel i).val=i:=by
      intro i hi
      exact min_eq_left (Finset.mem_range.mp hi).le
    have H:=asepFiniteRangeMarkedTwoAxisJointCharacteristic D hD ρ hρ hρ1 p.rate p.nonneg p.positive V W g h hg hh hRg hRh u v hGradU hGradV M N hML hNL
      (fun i:Fin (m+1)=>a i.val) (fun i:Fin (m+1)=>b i.val) m sel w hw
    dsimp only at H
    have h0:∀ᵐz∂μ,F 0 z=X 0 z∧G 0 z=Y 0 z:=by
      filter_upwards [hXCad,hYCad,asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 p.rate p.nonneg] with z hx hy hz
      have hx0:X 0 z=0:=hx.1
      have hy0:Y 0 z=0:=hy.1
      unfold F G asepFiniteRangeMarkedCenteredAxisDisplacement asepFiniteRangeMarkedAxisDisplacement
      simp [hx0,hy0,hz]
    have hF:=asepFiniteRangeMarkedCenteredDisplacementL2 D hD ρ hρ hρ1 p.rate p.nonneg 0
    have hG:=asepFiniteRangeMarkedCenteredDisplacementL2 D hD ρ hρ hρ1 p.rate p.nonneg 1
    have HH:=asepGenericTwoAxisCharacteristicTransfer μ F G X Y hF hG hXL hYL h0 hXE2 hYE2 m a b T
    dsimp only at HH
    have hEq:∀n z, (∑i∈Finset.range m,(a (sel i).val*(X (((n^2:ℕ):NNReal)*T (i+1)) z-X (((n^2:ℕ):NNReal)*T i) z)+b (sel i).val*(Y (((n^2:ℕ):NNReal)*T (i+1)) z-Y (((n^2:ℕ):NNReal)*T i) z)))=
      ∑i∈Finset.range m,(a i*(X (((n^2:ℕ):NNReal)*T (i+1)) z-X (((n^2:ℕ):NNReal)*T i) z)+b i*(Y (((n^2:ℕ):NNReal)*T (i+1)) z-Y (((n^2:ℕ):NNReal)*T i) z)):=by
      intro n z;apply Finset.sum_congr rfl;intro i hi;rw [hSel i hi]
    have hC:(∑i∈Finset.range m,(w i:ℝ)*‖(a (sel i).val:ℂ)•(asepFiniteRangeRawTagArrowField ρ D p.rate 0+u)+(b (sel i).val:ℂ)•(asepFiniteRangeRawTagArrowField ρ D p.rate 1+v)‖^2)=
      ∑i∈Finset.range m,(w i:ℝ)*‖(a i:ℂ)•(asepFiniteRangeRawTagArrowField ρ D p.rate 0+u)+(b i:ℂ)•(asepFiniteRangeRawTagArrowField ρ D p.rate 1+v)‖^2:=by
      apply Finset.sum_congr rfl;intro i hi;rw [hSel i hi]
    change Tendsto (fun n:ℕ=>∫z,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range m,(a (sel i).val*(X (((n^2:ℕ):NNReal)*T (i+1)) z-X (((n^2:ℕ):NNReal)*T i) z)+b (sel i).val*(Y (((n^2:ℕ):NNReal)*T (i+1)) z-Y (((n^2:ℕ):NNReal)*T i) z)))) ∂μ) atTop _ at H
    rw [hC] at H
    simp_rw [hEq] at H
    have HA:=tendsto_zero_iff_norm_tendsto_zero.mpr HH
    have HS:=HA.add H
    simp only [sub_add_cancel,zero_add] at HS
    have Hfloor:=HS.comp (tendsto_nat_floor_atTop (α:=ℝ))
    let U:=asepFiniteRangeRawTagArrowField ρ D p.rate 0+u
    let Z:=asepFiniteRangeRawTagArrowField ρ D p.rate 1+v
    have hX2(t:NNReal):(∫z,(X t z)^2 ∂μ)=(t:ℝ)*‖U‖^2:=by
      obtain ⟨hm,hMLT⟩:=hML t
      have HH:=asepFiniteRangeMarkedCorrectedLimitCrossMoment D hD ρ hρ hρ1 p.rate p.nonneg p.positive 0 0 V V g g hg hg hRg hRg u u hGradU hGradU t (M t) (M t) hm hm hMLT hMLT
      rw [inner_self_eq_norm_sq_to_K] at HH
      change (∫z,X t z*X t z ∂μ)=(t:ℝ)*((‖U‖:ℂ)^2).re at HH
      rw [←Complex.ofReal_pow,Complex.ofReal_re] at HH
      simpa only [pow_two] using HH
    have hY2(t:NNReal):(∫z,(Y t z)^2 ∂μ)=(t:ℝ)*‖Z‖^2:=by
      obtain ⟨hm,hNLT⟩:=hNL t
      have HH:=asepFiniteRangeMarkedCorrectedLimitCrossMoment D hD ρ hρ hρ1 p.rate p.nonneg p.positive 1 1 W W h h hh hh hRh hRh v v hGradV hGradV t (N t) (N t) hm hm hNLT hNLT
      rw [inner_self_eq_norm_sq_to_K] at HH
      change (∫z,Y t z*Y t z ∂μ)=(t:ℝ)*((‖Z‖:ℂ)^2).re at HH
      rw [←Complex.ofReal_pow,Complex.ofReal_re] at HH
      simpa only [pow_two] using HH
    have hDX(s t:NNReal)(hst:s≤t):(∫z,(X t z-X s z)^2 ∂μ)=((t:ℝ)-(s:ℝ))*‖U‖^2:=by
      rw [asepFiniteRangeMarkedMartingaleIncrementSquare D μ X hX hXL s t hst,hX2,hX2];ring
    have hDY(s t:NNReal)(hst:s≤t):(∫z,(Y t z-Y s z)^2 ∂μ)=((t:ℝ)-(s:ℝ))*‖Z‖^2:=by
      rw [asepFiniteRangeMarkedMartingaleIncrementSquare D μ Y hY hYL s t hst,hY2,hY2];ring
    let P:=fun (F:NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ) (r:ℝ) i z=>r⁻¹*F ((r^2).toNNReal*T i) z
    let J:=fun (F:NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ) (r:ℝ) i z=>(⌊r⌋₊:ℝ)⁻¹*F (((⌊r⌋₊^2:ℕ):NNReal)*T i) z
    have hP(F:NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ)(hF:∀t,MemLp (F t) 2 μ)(r:ℝ)(i:ℕ):MemLp (P F r i) 2 μ:=(hF _).const_mul _
    have hJ(F:NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ)(hF:∀t,MemLp (F t) 2 μ)(r:ℝ)(i:ℕ):MemLp (J F r i) 2 μ:=(hF _).const_mul _
    have hLF(i:ℕ):Tendsto (fun r=>∫z,|P F r i z-J F r i z| ∂μ) atTop (𝓝 0):=
      asepGenericRealScalePhysicalEndpoint μ F X hF hXL (h0.mono fun z hz=>hz.1) hXE2 _ (sq_nonneg _) hX2 hDX (T i)
    have hLG(i:ℕ):Tendsto (fun r=>∫z,|P G r i z-J G r i z| ∂μ) atTop (𝓝 0):=
      asepGenericRealScalePhysicalEndpoint μ G Y hG hYL (h0.mono fun z hz=>hz.2) hYE2 _ (sq_nonneg _) hY2 hDY (T i)
    have HT:=asepGenericEndpointCharacteristicTransfer μ atTop (P F) (P G) (J F) (J G) (hP F hF) (hP G hG) (hJ F hF) (hJ G hG) hLF hLG m a b
    dsimp only at HT
    have hEq2 (F G:NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ) (k:ℝ) (r:NNReal) (z:ASEPFiniteRangeMarkedRealTimePath D):
      (∑i∈Finset.range m,(a i*(k*F (r*T (i+1)) z-k*F (r*T i) z)+b i*(k*G (r*T (i+1)) z-k*G (r*T i) z)))=
      k*(∑i∈Finset.range m,(a i*(F (r*T (i+1)) z-F (r*T i) z)+b i*(G (r*T (i+1)) z-G (r*T i) z))):=by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
    simp_rw [P,J,hEq2] at HT
    have HT0:=tendsto_zero_iff_norm_tendsto_zero.mpr HT
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using HT0.add Hfloor
#print axioms asepFiniteRangeActualMarkedPhysicalJointCharacteristicRealCovariance
end
end ASEPTwoPin
