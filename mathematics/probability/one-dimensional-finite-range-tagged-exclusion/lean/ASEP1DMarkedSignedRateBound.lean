import ASEP1DMarkedSignedReverseEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem positiveRateFloor (S:Finset ℤ) (p:ℤ→ℝ):
    ∃δ:ℝ,0<δ∧∀z∈S,0<p z→δ≤p z:=by
  let U:=S.filter fun z=>0<p z
  by_cases h:U.Nonempty
  · obtain ⟨x,hx,hmin⟩:=Finset.exists_min_image U p h
    exact ⟨p x,(Finset.mem_filter.mp hx).2,fun z hz hp=>hmin z (Finset.mem_filter.mpr ⟨hz,hp⟩)⟩
  · refine ⟨1,by norm_num,?_⟩
    intro z hz hp
    exact False.elim (h ⟨z,Finset.mem_filter.mpr ⟨hz,hp⟩⟩)
theorem markedSignedArrow_rateBound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (δ:ℝ) (hδ:0<δ) (hP:∀z∈S,0<p z→δ≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (B:ℤ) (hB:0≤B) (e:ℤ×ℤ) (he:e∈signedArrowAlphabet S p B)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M):
    δ*(∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1)≤markedFiniteEnergy ρ hρ hρ1 S p (B+L) F:=by
  obtain ⟨u,z⟩:=e
  have hE:=Finset.mem_product.mp he
  have hu:|u|≤B:=by rw [abs_le];exact Finset.mem_Icc.mp hE.1
  have hPos:= (signedPositiveSteps_mem S p z).mp hE.2
  have hV (a b:ℤ) (hb:b∈S) (hpb:0<p b) (ha:|a|≤B+L):
      δ*(∫η,markedArrowCost a b F η ∂palmMeasure ρ hρ hρ1)≤markedFiniteEnergy ρ hρ hρ1 S p (B+L) F:=by
    unfold markedFiniteEnergy
    have ham:a∈Finset.Icc (-(B+L)) (B+L):=Finset.mem_Icc.mpr (abs_le.mp ha)
    calc
      _≤p b*(∫η,markedArrowCost a b F η ∂palmMeasure ρ hρ hρ1):=mul_le_mul_of_nonneg_right (hP b hb hpb) (markedArrowCost_integral_nonneg ρ hρ hρ1 a b F)
      _≤p b*∑u∈Finset.Icc (-(B+L)) (B+L),∫η,markedArrowCost u b F η ∂palmMeasure ρ hρ hρ1:=mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun u _=>markedArrowCost_integral_nonneg ρ hρ hρ1 u b F) ham) (hp b)
      _≤_:=Finset.single_le_sum (fun b _=>mul_nonneg (hp b) (Finset.sum_nonneg fun u _=>markedArrowCost_integral_nonneg ρ hρ hρ1 u b F)) hb
  rcases hPos with ⟨hz,hpz⟩|⟨hz,hpz⟩
  · exact hV u z hz hpz (by omega)
  · have hz0:z≠0:=by intro H;subst z;simp at hz;exact hS hz
    have hzr:|z|≤L:=by simpa using hZ (-z) hz
    have hr:|markedReverseSource u z|≤B+L:=by
      unfold markedReverseSource
      split_ifs
      · simp;omega
      · exact (abs_add_le u z).trans (by omega)
    exact (mul_le_mul_of_nonneg_left (markedReverseEnergy_bound ρ hρ hρ1 u z hz0 F hF M hM) hδ.le).trans (hV _ (-z) hz hpz hr)
theorem markedSignedAlphabet_rateBound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (δ:ℝ) (hδ:0<δ) (hP:∀z∈S,0<p z→δ≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (B:ℤ) (hB:0≤B)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M):
    δ*(∑e∈signedArrowAlphabet S p B,∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1)≤
    ((signedArrowAlphabet S p B).card:ℝ)*markedFiniteEnergy ρ hρ hρ1 S p (B+L) F:=by
  rw [Finset.mul_sum]
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (signedArrowAlphabet S p B) (fun e=>δ*(∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1)) _
    (fun e he=>markedSignedArrow_rateBound S p hp hS δ hδ hP L hL hZ ρ hρ hρ1 B hB e he F hF M hM)
#print axioms positiveRateFloor
#print axioms markedSignedArrow_rateBound
#print axioms markedSignedAlphabet_rateBound
end
end ASEP1D
