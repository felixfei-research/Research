import ASEPActualPalmGeneratorRangeCentered
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology intervalIntegral
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmHilbertTimeAverage (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (t:ℝ) (f:GlobalCloudL2):GlobalCloudL2:=
  t⁻¹ • ∫x in 0..t,(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P x f

theorem actualPalmHilbertTimeAverageContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (t:ℝ) (ht:0<t) (f g:GlobalCloudL2):
    ‖actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t f-
      actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t g‖≤‖f-g‖:=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  have h:‖(∫x in 0..t,S.P x f)-(∫x in 0..t,S.P x g)‖≤t*‖f-g‖:=
    (actualPalmIntegralSemigroupLipschitz S.P S.contract S.strongContinuous t ht.le).norm_sub_le f g
  unfold actualPalmHilbertTimeAverage
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul])

theorem actualPalmHilbertTimeAverageRangeBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (t:ℝ) (ht:0<t)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t a.2‖≤2*‖a.1‖/t:=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S,actualPalmIntegralGeneratorGraph_mem] at ha
  unfold actualPalmHilbertTimeAverage
  change ‖t⁻¹ • (∫x in 0..t,S.P x a.2)‖≤_
  rw [←ha t ht.le,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  have h:‖S.P t a.1-a.1‖≤2*‖a.1‖:=(norm_sub_le _ _).trans (by linarith only [S.contract t ht.le a.1])
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq (by rw [div_eq_mul_inv,mul_comm])

theorem actualPalmHilbertCenteredMeanErgodic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (hf:f ∅=0):
    Tendsto (fun t=>actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t f) atTop (𝓝 0):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R:=actualPalmGraphOutputRange ρ p
  have hmem:f∈R.topologicalClosure:=(actualPalmGraphCenteredOutputDense ρ hρ hρ1 p hp hpos f).mpr hf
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
  have hdist:=actualPalmHilbertTimeAverageContract ρ hρ hρ1 p hp hpos t htpos f a.2
  have hbound:=actualPalmHilbertTimeAverageRangeBound ρ hρ hρ1 p hp hpos t htpos a ha
  rw [dist_eq_norm,sub_zero]
  rw [dist_eq_norm] at hd
  change ‖f-a.2‖<ε/2 at hd
  have htri:‖actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t f‖≤
      ‖actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t f-actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t a.2‖+
      ‖actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t a.2‖:=by
    simpa only [sub_add_cancel] using (norm_add_le
      (actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t f-actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t a.2)
      (actualPalmHilbertTimeAverage ρ hρ hρ1 p hp hpos t a.2))
  linarith only [htri,hdist,hbound,hd,hsmall]

#print axioms actualPalmHilbertTimeAverageContract
#print axioms actualPalmHilbertTimeAverageRangeBound
#print axioms actualPalmHilbertCenteredMeanErgodic
end
end ASEPTwoPin
