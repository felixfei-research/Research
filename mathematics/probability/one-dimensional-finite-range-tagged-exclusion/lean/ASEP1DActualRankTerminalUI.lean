import ASEP1DGenericAsymptoticSquareUI
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualRank_terminalUI (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    asymptoticSquareUI (pathLaw S ρ hρ hρ1 p hp) atTop (fun t:NNReal=>fun ω=>(Real.sqrt (t:ℝ))⁻¹*(actualOrderRank S ω t:ℝ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let X:=fun t:NNReal=>fun ω=>(Real.sqrt (t:ℝ))⁻¹*(actualOrderRank S ω t:ℝ)
  have hX(t:NNReal):MemLp (X t) 2 μ:=(actualRank_memLp S hS ρ hρ hρ1 p hp hpos t).const_mul _
  apply asymptoticSquareUI_of_approx μ atTop X hX
  intro ε he
  by_cases hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b
  · have hControl:=rankControlAll_exists S p hp hS hgen hdiv L (by omega) hZ 1 (by norm_num)
    obtain ⟨j,F,hJ,M,hJoint,hN,hNL,hM,hCad,hTerm,hFunc⟩:=actualRankFunctionalTerminalKV_general ρ hρ hρ1 S p hp 1 (by norm_num) hControl hS hsym L hL hZ hpos hm
    let N:=fun t ω=>actualRankMartingale S p hp t ω+M t ω
    let c:=Real.sqrt (ε/8)
    have hc:0<c:=Real.sqrt_pos.mpr (by positivity)
    obtain ⟨n,hn⟩:∃n:ℕ,‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖<c:=((Metric.tendsto_nhds.mp hJ) c hc).exists.imp (fun n hn=>by simpa [dist_eq_norm] using hn)
    let D:=fun t=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F n) t
    let R:=fun t ω=>actualRankMartingale S p hp t ω
    let Y:=fun t:NNReal=>fun ω=>(Real.sqrt (t:ℝ))⁻¹*(R t ω+D t ω)
    obtain ⟨C,hC,hD4⟩:=lineMarkedDynkin_terminalFourth ρ hρ hρ1 S hS p hp hpos L (by omega) hZ (F n)
    let C1:=4*(rankSquareCoefficientBound S p)^2+3*rankFourthStepConstant S p
    have hK:0≤rankFourthStepConstant S p:=by
      have H:=rankMartingaleIncrement_smallFourth S hS ρ hρ hρ1 p hp hpos 0 1 (by norm_num) le_rfl
      simp only [NNReal.coe_one,mul_one] at H
      exact (integral_nonneg fun _=>by positivity).trans H
    have hC1:0≤C1:=by unfold C1; positivity
    have hJ2:‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖^2≤ε/8:=by
      have H:=pow_le_pow_left₀ (norm_nonneg _) hn.le 2
      change ‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖^2≤(Real.sqrt (ε/8))^2 at H
      rwa [Real.sq_sqrt (show 0≤ε/8 by positivity)] at H
    refine ⟨Y,16*(C1+C),by positivity,?_⟩
    have hTerm':∀ᶠt:NNReal in atTop,(t:ℝ)⁻¹*(∫ω,((actualOrderRank S ω t:ℝ)-N t ω)^2∂μ)≤ε/4:=
      ((tendsto_order.1 hTerm).2 (ε/4) (by positivity)).mono fun _ h=>h.le
    filter_upwards [hTerm',eventually_ge_atTop (1:NNReal)] with t ht ht1
    have ht1':(1:ℝ)≤t:=NNReal.coe_le_coe.mpr ht1
    have ht0:(0:ℝ)<t:=by linarith
    have hR4:=actualRankMartingale_memLp4 S hS ρ hρ hρ1 p hp hpos t
    have hD4t:=realMemLp4_of_integrableFourth μ (D t) (Lp.memLp _).aestronglyMeasurable (hD4 t).1
    have hY4:MemLp (Y t) 4 μ:=(hR4.add hD4t).const_mul _
    refine ⟨hY4.mono_exponent (by norm_num),?_,asepGenericL4Fourth _ hY4,?_⟩
    · obtain ⟨hML,hMLlim,hMLnorm⟩:=hM t
      have hL2:=lineMarkedDynkin_limitDistance ρ hρ hρ1 S hS p hp hpos L (by omega) hZ j F hJ t (hML.toLp _) hMLlim n
      have hDD:MemLp (fun ω=>D t ω-M t ω) 2 μ:=(Lp.memLp _).sub hML
      have hDsq:(∫ω,(D t ω-M t ω)^2∂μ)=(t:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖^2:=by
        rw [←actualPalmRealLpSquareIntegral _ _ hDD]
        have HH: hDD.toLp (fun ω=>D t ω-M t ω)=D t-hML.toLp (M t):=by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp hDD,Lp.coeFn_sub (D t) (hML.toLp (M t)),MemLp.coeFn_toLp hML] with ω ha hb hc
          rw [ha,hb]
          change D t ω-M t ω=D t ω-(hML.toLp (M t)) ω
          rw [hc]
        rw [HH]
        change ‖lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F n) t-hML.toLp (M t)‖^2=_
        rw [hL2,mul_pow,Real.sq_sqrt ht0.le]
      have hRterm:MemLp (fun ω=>(actualOrderRank S ω t:ℝ)-N t ω) 2 μ:=(actualRank_memLp S hS ρ hρ hρ1 p hp hpos t).sub (hNL t)
      have hXY:MemLp (fun ω=>X t ω-Y t ω) 2 μ:=(hX t).sub (hY4.mono_exponent (by norm_num))
      have hI:=integral_mono ((memLp_two_iff_integrable_sq hXY.aestronglyMeasurable).mp hXY)
        ((((memLp_two_iff_integrable_sq hRterm.aestronglyMeasurable).mp hRterm).const_mul (2/(t:ℝ))).add (((memLp_two_iff_integrable_sq hDD.aestronglyMeasurable).mp hDD).const_mul (2/(t:ℝ))))
        (fun ω=>by
          change (X t ω-Y t ω)^2≤2/(t:ℝ)*((actualOrderRank S ω t:ℝ)-N t ω)^2+2/(t:ℝ)*(D t ω-M t ω)^2
          unfold X Y N R
          rw [←mul_sub,mul_pow,inv_pow,Real.sq_sqrt ht0.le]
          have H:((actualOrderRank S ω t:ℝ)-(actualRankMartingale S p hp t ω+D t ω))^2≤
            2*((actualOrderRank S ω t:ℝ)-(actualRankMartingale S p hp t ω+M t ω))^2+2*(D t ω-M t ω)^2:=by
              nlinarith [sq_nonneg ((actualOrderRank S ω t:ℝ)-(actualRankMartingale S p hp t ω+M t ω)+(D t ω-M t ω))]
          have J:=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr ht0.le)
          convert J using 1 <;> ring)
      simp only [Pi.add_apply] at hI
      rw [integral_add (((memLp_two_iff_integrable_sq hRterm.aestronglyMeasurable).mp hRterm).const_mul _) (((memLp_two_iff_integrable_sq hDD.aestronglyMeasurable).mp hDD).const_mul _),integral_const_mul,integral_const_mul,hDsq] at hI
      have h1:2/(t:ℝ)*(∫ω,((actualOrderRank S ω t:ℝ)-N t ω)^2∂μ)≤ε/2:=by linarith only [ht,show 2/(t:ℝ)*(∫ω,((actualOrderRank S ω t:ℝ)-N t ω)^2∂μ)=2*((t:ℝ)⁻¹*(∫ω,((actualOrderRank S ω t:ℝ)-N t ω)^2∂μ)) by ring]
      have h2:2/(t:ℝ)*((t:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖^2)≤ε/4:=by
        rw [show 2/(t:ℝ)*((t:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖^2)=2*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖^2 by field_simp]
        linarith
      linarith
    · have hI:=integral_mono (asepGenericL4Fourth _ hY4) (((asepGenericL4Fourth _ hR4).add (hD4 t).1).const_mul (8/(t:ℝ)^2))
        (fun ω=>by
          change (Y t ω)^4≤8/(t:ℝ)^2*((R t ω)^4+(D t ω)^4)
          unfold Y
          rw [mul_pow,inv_pow,show (Real.sqrt (t:ℝ))^4=(t:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt ht0.le]]
          have H:(R t ω+D t ω)^4≤8*((R t ω)^4+(D t ω)^4):=by
            have H1:(R t ω+D t ω)^2≤2*((R t ω)^2+(D t ω)^2):=by nlinarith [sq_nonneg (R t ω-D t ω)]
            have H2:=pow_le_pow_left₀ (sq_nonneg _) H1 2
            nlinarith [sq_nonneg ((R t ω)^2-(D t ω)^2)]
          have HH:=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (sq_nonneg (t:ℝ)))
          convert HH using 1 <;> ring)
      rw [integral_const_mul] at hI
      simp only [Pi.add_apply] at hI
      rw [integral_add (asepGenericL4Fourth _ hR4) (hD4 t).1] at hI
      have hRbound:(∫ω,(R t ω)^4∂μ)≤C1*((t:ℝ)^2+(t:ℝ)):=by
        apply (rankMartingale_terminalFourth S hS ρ hρ hρ1 p hp hpos t).trans
        unfold C1
        nlinarith [mul_nonneg (sq_nonneg (rankSquareCoefficientBound S p)) ht0.le,mul_nonneg hK (sq_nonneg (t:ℝ))]
      have H:=add_le_add hRbound (hD4 t).2
      have H1:=mul_le_mul_of_nonneg_left H (show 0≤8/(t:ℝ)^2 by positivity)
      have hTb:(t:ℝ)^2+(t:ℝ)≤2*(t:ℝ)^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr ht1') ht0.le]
      have H2:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTb (show 0≤C1+C by positivity)) (show 0≤8/(t:ℝ)^2 by positivity)
      have hEq:8/(t:ℝ)^2*(C1*((t:ℝ)^2+(t:ℝ))+C*((t:ℝ)^2+(t:ℝ)))=8/(t:ℝ)^2*((C1+C)*((t:ℝ)^2+(t:ℝ))):=by ring
      rw [hEq] at H1
      have hFin:8/(t:ℝ)^2*((C1+C)*(2*(t:ℝ)^2))=16*(C1+C):=by field_simp;ring
      exact hI.trans (H1.trans (H2.trans_eq hFin))
  · have hNear:=generating_singleLength_nearest S p hS hgen hdiv
    have hZero:=nearest_rankZeroAllAE S hS ρ hρ hρ1 p hp hpos hNear
    refine ⟨fun _ _=>0,0,le_rfl,Eventually.of_forall fun t=>?_⟩
    have H:∀ᵐω∂μ,X t ω=0:=by filter_upwards [hZero] with ω h;unfold X;rw [h t];simp
    refine ⟨memLp_const 0,?_,by simp,by simp⟩
    rw [integral_congr_ae (g:=fun _=>0) (by filter_upwards [H] with ω h;simp [h]),integral_zero]
    exact he.le
#print axioms actualRank_terminalUI
end
end ASEP1D
