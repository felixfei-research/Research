import ASEPFiniteRangeMarkedTaggedKVVectorStrictMomentBracket
import ASEPFiniteRangeMarkedTwoAxisJointCharacteristic
import ASEPGenericTwoAxisCharacteristicTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangeActualMarkedPhysicalJointCharacteristic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
      (∀m:ℕ,∀a b:ℕ→ℝ,∀w:ℕ→NNReal,(∀i,w i≤1)→
        let T:=fun i=>∑j∈Finset.range i,w j
        Tendsto (fun n:ℕ=>∫z,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range m,
          (a i*(F (((n^2:ℕ):NNReal)*T (i+1)) z-F (((n^2:ℕ):NNReal)*T i) z)+
           b i*(G (((n^2:ℕ):NNReal)*T (i+1)) z-G (((n^2:ℕ):NNReal)*T i) z)))) ∂μ) atTop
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
  refine ⟨u,v,?_,?_⟩
  · intro a b hab
    exact asepFiniteRangeCovariancePositiveSpanning ρ hρ hρ1 D hD p.rate p.nonneg p.positive
      (fun n=>asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))
      (fun n=>asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (W n) (h n) (hh n))
      u v hGradU hGradV i j hi hj hd a b hab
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
    simpa only [sub_add_cancel,zero_add] using HA.add H
#print axioms asepFiniteRangeActualMarkedPhysicalJointCharacteristic
end
end ASEPTwoPin
