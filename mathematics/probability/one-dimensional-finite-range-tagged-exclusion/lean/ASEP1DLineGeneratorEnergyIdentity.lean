import ASEP1DLineResolventDense
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineGeneratorRaw_meanZero (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    (∫η,lineGeneratorRaw m S p R L F.1 η ∂palmMeasure ρ hρ hρ1)=0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  have H:=lineObserved_weightedDynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ F 1 (fun _=>1) stronglyMeasurable_const (integrable_const _)
  simp only [one_mul] at H
  have he(v:NNReal):(∫a,F.1 (lineObserved m S a v) ∂μ)=∫η,F.1 η ∂palmMeasure ρ hρ hρ1:=by
    rw [←integral_map (lineObservedMP m S hS ρ hρ hρ1 p hp hpos v).measurable.aemeasurable F.2.1.aestronglyMeasurable,lineObserved_stationary m S hS ρ hρ hρ1 p hp hpos v]
  have hg(v:NNReal):(∫a,G.1 (lineObserved m S a v) ∂μ)=∫η,G.1 η ∂palmMeasure ρ hρ hρ1:=by
    rw [←integral_map (lineObservedMP m S hS ρ hρ hρ1 p hp hpos v).measurable.aemeasurable G.2.1.aestronglyMeasurable,lineObserved_stationary m S hS ρ hρ hρ1 p hp hpos v]
  change (∫a,F.1 (lineObserved m S a 1) ∂μ)-(∫a,F.1 (lineObserved m S a 0) ∂μ)=∫v in 0..((1:NNReal):ℝ),∫a,G.1 (lineObserved m S a v.toNNReal) ∂μ at H
  simp_rw [he,sub_self,hg] at H
  simp only [NNReal.coe_one,intervalIntegral.integral_const,sub_zero,one_smul] at H
  rw [←lineGeneratorLinear_evalRadius m S hS p hp L R hL hR hZ F hF]
  exact H.symm
def lineCylinderSquare (F:LineCylinderSpace):LineCylinderSpace:=
  ⟨fun η=>(F.1 η)^2,by
    obtain ⟨hM,⟨C,hC⟩,R,hR,hS⟩:=F.2
    refine ⟨hM.pow_const 2,⟨C^2,?_⟩,R,hR,?_⟩
    · intro η
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC η) 2
    · intro η ξ h;change (F.1 η)^2=(F.1 ξ)^2;rw [hS _ _ h]⟩
theorem lineCylinderSquare_support (F:LineCylinderSpace) (R:ℤ) (hF:orderPhysicalSupport R F.1):
    orderPhysicalSupport R (lineCylinderSquare F).1:=by
  intro η ξ h
  change (F.1 η)^2=(F.1 ξ)^2
  rw [hF _ _ h]
def lineArrowSquare (m:Bool) (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*∑u∈Finset.Icc (-(R+L)) (R+L),((if m then F (markedArrowUpdate u z η) else F (orderArrowUpdate η u z))-F η)^2
theorem lineGeneratorRaw_squareIdentity (m:Bool) (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:LineCylinderSpace) (η:ℤ→Bool):
    lineGeneratorRaw m S p R L (lineCylinderSquare F).1 η-2*F.1 η*lineGeneratorRaw m S p R L F.1 η=lineArrowSquare m S p R L F.1 η:=by
  cases m <;> simp only [lineGeneratorRaw,Bool.false_eq_true,if_false,if_true,lineArrowSquare,markedEnvGenerator,orderEnvGenerator,lineCylinderSquare]
  all_goals
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    rw [←mul_assoc,mul_comm (2*F.1 η) _,mul_assoc,←mul_sub,Finset.mul_sum,←Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
theorem lineArrowSquare_integrable (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:LineCylinderSpace):
    Integrable (lineArrowSquare m S p R L F.1) (palmMeasure ρ hρ hρ1):=by
  obtain ⟨hF,⟨C,hC⟩,_⟩:=F.2
  unfold lineArrowSquare
  apply integrable_finset_sum
  intro z hz
  apply Integrable.const_mul
  apply integrable_finset_sum
  intro u hu
  cases m <;> simp only [Bool.false_eq_true,if_false,if_true]
  · exact boundedDifference_square_integrable ρ hρ hρ1 _ hF C hC _ _ (orderArrowUpdate_measurable u z) measurable_id
  · exact boundedDifference_square_integrable ρ hρ hρ1 _ hF C hC _ _ (markedArrowUpdate_measurable u z) measurable_id
theorem lineGenerator_energyIdentity (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F))=
      ∫η,lineArrowSquare m S p R L F.1 η ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  let G2:=lineGeneratorLinear m S hS p hp L hL hZ (lineCylinderSquare F)
  have hG:Integrable G.1 μ:=boundedMeasurable_integrable ρ hρ hρ1 _ G.2.1 G.2.2.1.choose G.2.2.1.choose_spec
  have hG2:Integrable G2.1 μ:=boundedMeasurable_integrable ρ hρ hρ1 _ G2.2.1 G2.2.2.1.choose G2.2.2.1.choose_spec
  have hFG:Integrable (fun η=>F.1 η*G.1 η) μ:=hG.bdd_mul F.2.1.stronglyMeasurable.aestronglyMeasurable ⟨F.2.2.1.choose,fun η=>by rw [Real.norm_eq_abs];exact F.2.2.1.choose_spec η⟩
  have HE:(fun η=>G2.1 η-2*(F.1 η*G.1 η))=lineArrowSquare m S p R L F.1:=by
    ext η
    rw [show G.1=lineGeneratorRaw m S p R L F.1 from lineGeneratorLinear_evalRadius m S hS p hp L R hL hR hZ F hF,
      show G2.1=lineGeneratorRaw m S p R L (lineCylinderSquare F).1 from lineGeneratorLinear_evalRadius m S hS p hp L R hL hR hZ (lineCylinderSquare F) (lineCylinderSquare_support F R hF)]
    nlinarith [lineGeneratorRaw_squareIdentity m S p R L F η]
  have H0:∫η,G2.1 η ∂μ=0:=by
    rw [show G2.1=lineGeneratorRaw m S p R L (lineCylinderSquare F).1 from lineGeneratorLinear_evalRadius m S hS p hp L R hL hR hZ (lineCylinderSquare F) (lineCylinderSquare_support F R hF)]
    exact lineGeneratorRaw_meanZero m S hS ρ hρ hρ1 p hp hpos L R hL hR hZ (lineCylinderSquare F) (lineCylinderSquare_support F R hF)
  rw [←HE,integral_sub hG2 (hFG.const_mul _),integral_const_mul,H0,zero_sub,lineCylinder_inner]
  have H:(∫η,(lineCylinderToLp ρ hρ hρ1 F) η*G.1 η ∂μ)=∫η,F.1 η*G.1 η ∂μ:=integral_congr_ae (by filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F)] with η hη;change ((MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 F)) η)*G.1 η=_;rw [hη])
  rw [H]
  ring
#print axioms lineGeneratorRaw_meanZero
#print axioms lineCylinderSquare_support
#print axioms lineGeneratorRaw_squareIdentity
#print axioms lineArrowSquare_integrable
#print axioms lineGenerator_energyIdentity
end
end ASEP1D
