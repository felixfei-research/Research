import ASEPFiniteRangeGraphRangeCentered
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology intervalIntegral
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeHilbertTimeAverage (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (t:ℝ) (f:GlobalCloudL2):GlobalCloudL2:=
  t⁻¹ • ∫x in 0..t,asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp x f

theorem asepFiniteRangeHilbertTimeAverageContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (t:ℝ) (ht:0<t) (f g:GlobalCloudL2):
    ‖asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t f-
      asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t g‖≤‖f-g‖:=by
  let P:=asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp
  have h:‖(∫x in 0..t,P x f)-(∫x in 0..t,P x g)‖≤t*‖f-g‖:=
    (actualPalmIntegralSemigroupLipschitz P (asepFiniteRangeHilbertSemigroupRealContract ρ hρ hρ1 D hD p hp) (asepFiniteRangeHilbertSemigroupRealStrongContinuous ρ hρ hρ1 D hD p hp hpos) t ht.le).norm_sub_le f g
  unfold asepFiniteRangeHilbertTimeAverage
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul])

theorem asepFiniteRangeHilbertTimeAverageRangeBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (t:ℝ) (ht:0<t)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ‖asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t a.2‖≤2*‖a.1‖/t:=by
  let P:=asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp
  change a∈asepFiniteRangeClosedGeneratorGraph ρ D p at ha
  rw [asepFiniteRangeClosedGraphActual ρ hρ hρ1 D hD p hp hpos,actualPalmIntegralGeneratorGraph_mem] at ha
  unfold asepFiniteRangeHilbertTimeAverage
  change ‖t⁻¹ • (∫x in 0..t,P x a.2)‖≤_
  rw [←ha t ht.le,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  have h:‖P t a.1-a.1‖≤2*‖a.1‖:=(norm_sub_le _ _).trans (by linarith only [(asepFiniteRangeHilbertSemigroupRealContract ρ hρ hρ1 D hD p hp) t ht.le a.1])
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq (by rw [div_eq_mul_inv,mul_comm])

theorem asepFiniteRangeHilbertCenteredMeanErgodic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (hf:f ∅=0):
    Tendsto (fun t=>asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t f) atTop (𝓝 0):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R:=asepFiniteRangeGraphOutputRange ρ D p
  have hmem:f∈R.topologicalClosure:=(asepFiniteRangeGraphCenteredOutputDense ρ hρ hρ1 D hD p hp hpos f).mpr hf
  have hcl:f∈closure (R:Set GlobalCloudL2):=by rwa [←Submodule.topologicalClosure_coe]
  obtain ⟨g,hg,hd⟩:=Metric.mem_closure_iff.mp hcl (ε/2) (by linarith)
  obtain ⟨a,ha,rfl⟩:=Submodule.mem_map.mp hg
  refine ⟨max 1 (4*‖a.1‖/ε+1),?_⟩
  intro t ht
  have htpos:0<t:=lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have ht' :4*‖a.1‖/ε<t:=lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans ht)
  have hsmall:2*‖a.1‖/t<ε/2:=by
    rw [div_lt_iff₀ htpos] 
    have H:4*‖a.1‖<t*ε:=(div_lt_iff₀ hε).mp ht'
    nlinarith only [H]
  have hdist:=asepFiniteRangeHilbertTimeAverageContract ρ hρ hρ1 D hD p hp hpos t htpos f a.2
  have hbound:=asepFiniteRangeHilbertTimeAverageRangeBound ρ hρ hρ1 D hD p hp hpos t htpos a ha
  rw [dist_eq_norm,sub_zero]
  rw [dist_eq_norm] at hd
  change ‖f-a.2‖<ε/2 at hd
  have htri:‖asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t f‖≤
      ‖asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t f-asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t a.2‖+
      ‖asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t a.2‖:=by
    simpa only [sub_add_cancel] using (norm_add_le
      (asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t f-asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t a.2)
      (asepFiniteRangeHilbertTimeAverage ρ hρ hρ1 D hD p hp hpos t a.2))
  linarith only [htri,hdist,hbound,hd,hsmall]

#print axioms asepFiniteRangeHilbertTimeAverageContract
#print axioms asepFiniteRangeHilbertTimeAverageRangeBound
#print axioms asepFiniteRangeHilbertCenteredMeanErgodic
end
end ASEPTwoPin
