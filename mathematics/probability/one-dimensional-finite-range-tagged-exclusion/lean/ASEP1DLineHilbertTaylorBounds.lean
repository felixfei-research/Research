import ASEP1DLineHilbertDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem lineCylinderToLp_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (C:ℝ) (hC:∀η,|F.1 η|≤C):
    ‖lineCylinderToLp ρ hρ hρ1 F‖≤C:=by
  have hC0:0≤C:=(abs_nonneg _).trans (hC (fun _=>false))
  have H:=Lp.norm_le_of_ae_bound (f:=lineCylinderToLp ρ hρ hρ1 F) hC0 (by
    filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F)] with η hη
    change ‖(MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 F)) η‖≤C
    rw [hη,Real.norm_eq_abs];exact hC η)
  simpa [measureUnivNNReal] using H
theorem lineGeneratorLinear_evalRadius (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    (lineGeneratorLinear m S hS p hp L hL hZ F).1=lineGeneratorRaw m S p R L F.1:=
  lineGeneratorRaw_equalRadius m S p L _ R (physicalCylinderRadius_spec F).1 hR hZ F.1 (physicalCylinderRadius_spec F).2 hF
theorem lineTaylorGenerator_support (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (n:ℕ) (F:LineCylinderSpace) (hF:orderPhysicalSupport (ambientRadius L n) F.1):
    orderPhysicalSupport (ambientRadius L (n+1)) (lineGeneratorLinear m S hS p hp L hL hZ F).1:=by
  rw [lineGeneratorLinear_evalRadius m S hS p hp L _ hL (ambientRadius_nonneg L hL n) hZ F hF,←ambientRadius_succ]
  cases m
  · exact orderEnvGenerator_support S p _ L hL hZ _ hF
  · exact markedEnvGenerator_support S p hS _ L hL hZ _ hF
theorem lineTaylorGenerator_bound (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (n:ℕ) (F:LineCylinderSpace) (hF:orderPhysicalSupport (ambientRadius L n) F.1) (C:ℝ) (hC:∀η,|F.1 η|≤C):
    ∀η,|(lineGeneratorLinear m S hS p hp L (by omega) hZ F).1 η|≤ambientTaylorRate S p L*((n+1:ℕ):ℝ)*C:=by
  intro η
  have hL0:0≤L:=by omega
  rw [lineGeneratorLinear_evalRadius m S hS p hp L _ hL0 (ambientRadius_nonneg L hL0 n) hZ F hF]
  cases m
  · exact ambientTaylorGenerator_bound S p hp L hL n F.1 C hC η
  · change |markedEnvGenerator S p (ambientRadius L n) L F.1 η|≤_
    have hC0:0≤C:=(abs_nonneg (F.1 η)).trans (hC η)
    have hp0:0≤∑z∈S,p z:=Finset.sum_nonneg fun z hz=>hp z
    apply (markedEnvGenerator_bound S p hp (ambientRadius L n) L (ambientRadius_nonneg L hL0 n) hL0 F.1 C hC η).trans
    unfold ambientTaylorRate ambientRadius
    push_cast
    have hLr:(1:ℝ)≤(L:ℝ):=by exact_mod_cast hL
    have hn:(0:ℝ)≤(n:ℝ):=by positivity
    have hA:2*((2:ℝ)*(L:ℝ)*(n:ℝ)+(L:ℝ))+1≤((4:ℝ)*(L:ℝ)+1)*((n:ℝ)+1):=by nlinarith
    calc
      _≤(∑z∈S,p z)*(((4:ℝ)*(L:ℝ)+1)*((n:ℝ)+1))*(2*C):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hp0) (by positivity)
      _=_:=by ring
theorem lineHilbertMoment_measurable (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (h:LineL2 ρ hρ hρ1) (F:LineCylinderSpace):
    Measurable (fun t:NNReal=>inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))):=by
  simp_rw [linePairOperator_pairCylinder]
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)=>h (lineObserved m S a 0)*F.1 (lineObserved m S a t)
  have hM:Measurable (fun a=>h (lineObserved m S a 0)):=(Lp.stronglyMeasurable h).measurable.comp ((lineObserved_adapted m S 0).mono (asepFiniteRangeMarkedNaturalPastLE _ 0) le_rfl)
  have hg:Measurable (Function.uncurry g):=(hM.comp measurable_fst).mul (F.2.1.comp (lineObserved_jointMeasurable m S))
  exact (StronglyMeasurable.integral_prod_left (μ:=pathLaw S ρ hρ hρ1 p hp) hg.stronglyMeasurable).measurable
theorem lineHilbertMoment_bound (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (h:LineL2 ρ hρ hρ1) (F:LineCylinderSpace) (C:ℝ) (hC:∀η,|F.1 η|≤C) (t:NNReal):
    |inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))|≤‖h‖*C:=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((linePairOperator_contract m S hS ρ hρ hρ1 p hp hpos t _).trans (lineCylinderToLp_bound ρ hρ hρ1 F C hC)) (norm_nonneg _))
#print axioms lineCylinderToLp_bound
#print axioms lineGeneratorLinear_evalRadius
#print axioms lineTaylorGenerator_support
#print axioms lineTaylorGenerator_bound
#print axioms lineHilbertMoment_measurable
#print axioms lineHilbertMoment_bound
end
end ASEP1D
