import ASEP1DActualRankFunctionalTerminalKV
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4500000
theorem actualRank_memLp (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal):MemLp (fun a=>(actualOrderRank S a t:ℝ)) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  apply (memLp_congr_ae _).mpr (actualRankAdapted_memLp S hS ρ hρ hρ1 p hp hpos t)
  filter_upwards [actualRankAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a ha hz
  rw [ha t,hz,sub_zero]
theorem rankCompleted_terminalEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (j:LineJumpL2 ρ hρ hρ1 S) (F:ℕ→LineCylinderSpace) (R:ℕ→ℤ)
    (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (M:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hL2:∀t,∃hG:MemLp (M t) 2 (pathLaw S ρ hρ hρ1 p hp),
      Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) t) atTop (𝓝 (hG.toLp _)))
    (hN:asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) (fun t a=>actualRankMartingale S p hp t a+M t a)):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let N:=fun t a=>actualRankMartingale S p hp t a+M t a
    let σ:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2
    (∀ᵐa∂μ,N 0 a=0)∧(∀t,∫a,(N t a)^2∂μ=(t:ℝ)*σ)∧
      (∀s t:NNReal,s≤t→∫a,(N t a-N s a)^2∂μ=((t:ℝ)-(s:ℝ))*σ):=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let N:=fun t a=>actualRankMartingale S p hp t a+M t a
  let σ:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2
  obtain ⟨Q,B,hQ,hMean,hQ0,hSq,hBP,hBI⟩:=rankCompletedSquareMartingale S hS ρ hρ hρ1 p hp hpos L hL hZ F R hR j hJ M hL2 hN
  have hNL(t:NNReal):MemLp (N t) 2 μ:=(actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos t).add (hL2 t).choose
  have hM0:∀ᵐa∂μ,M 0 a=0:=by
    have hDist:=lineMarkedPhysicalLimitDistance ρ hρ hρ1 S hS p hp hpos L hL hZ j F R hR hJ 0 (M 0) (hL2 0).choose (hL2 0).choose_spec 0
    have he:∀a,asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R 0)) (lineCylinderCoeff ρ (R 0) (F 0).1) 0 a=0:=by
      intro a;unfold asepFiniteRangeMarkedEnvMartingale asepFiniteRangeMarkedAdaptedSupIntegral;simp
    simp only [he,sub_zero,NNReal.coe_zero,zero_mul] at hDist
    have H:=actualPalmRealLpSquareIntegral μ (M 0) (hL2 0).choose
    rw [hDist] at H
    have H0:((hL2 0).choose.toLp (M 0))=0:=norm_eq_zero.mp (by nlinarith : ‖(hL2 0).choose.toLp (M 0)‖=0)
    filter_upwards [MemLp.coeFn_toLp (hL2 0).choose,Lp.coeFn_zero ℝ 2 μ] with a ha hb
    rw [H0,hb] at ha
    exact ha.symm
  have h0:∀ᵐa∂μ,N 0 a=0:=by
    filter_upwards [hM0,actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a ha hb
    unfold N
    rw [ha,hb 0,sub_self,actualRankDriftIntegral,intervalIntegral.integral_same]
    norm_num
  have hBmean:∀t,(∫a,B t a∂μ)=(t:ℝ)*σ:=by
    intro t
    have H':=(lineStationaryL1_integral_mean true S hS ρ hρ hρ1 p hp hpos Q (Lp.stronglyMeasurable Q).measurable (memLp_one_iff_integrable.mp (Lp.memLp Q)) 0 t (zero_le _)).2
    have he:(B t)=ᵐ[μ] lineL1TimeIntegral true S Q t:=hBP.mono fun a ha=>ha.1 t
    rw [integral_congr_ae he]
    rw [NNReal.coe_zero,sub_zero,hMean] at H'
    exact H'
  have hE2:∀t,(∫a,(N t a)^2∂μ)=(t:ℝ)*σ:=by
    intro t
    have H0:(∫a,(N 0 a)^2-B 0 a∂μ)=0:=by
      apply integral_eq_zero_of_ae
      filter_upwards [h0,hBP] with a ha hb
      rw [ha,hb.2.1];norm_num
    have H:=hSq.2.2 0 t (zero_le _) univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at H
    rw [H0,integral_sub ((memLp_two_iff_integrable_sq (hNL t).aestronglyMeasurable).mp (hNL t)) (hBI t)] at H
    linarith [hBmean t]
  refine ⟨h0,hE2,?_⟩
  intro s t hst
  have H:=asepGenericMartingaleSquareIncrement (asepFiniteRangeMarkedNaturalPastLE _ s) μ (N s) (N t) (B s) (B t) (hNL s) (hNL t) (hBI s) (hBI t) (hN.1 s)
    (by intro C hC;rw [integral_sub (hN.2.1 t).integrableOn (hN.2.1 s).integrableOn,hN.2.2 s t hst C hC,sub_self])
    (by intro C hC;rw [integral_sub (hSq.2.1 t).integrableOn (hSq.2.1 s).integrableOn,hSq.2.2 s t hst C hC,sub_self]) univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at H
  change (∫a,(N t-N s) a^2-(B t-B s) a∂μ)=0 at H
  change (∫a,(N t-N s) a^2∂μ)=((t:ℝ)-(s:ℝ))*σ
  rw [integral_sub ((memLp_two_iff_integrable_sq ((hNL t).sub (hNL s)).aestronglyMeasurable).mp ((hNL t).sub (hNL s))) ((hBI t).sub (hBI s))] at H
  simp only [Pi.sub_apply] at H
  rw [integral_sub (hBI t) (hBI s),hBmean,hBmean] at H
  simp only [Pi.sub_apply]
  linarith
#print axioms actualRank_memLp
#print axioms rankCompleted_terminalEnergy
end
end ASEP1D
