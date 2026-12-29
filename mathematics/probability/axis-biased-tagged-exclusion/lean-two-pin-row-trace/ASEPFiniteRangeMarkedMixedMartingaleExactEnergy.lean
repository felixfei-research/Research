import ASEPFiniteRangeMarkedMixedMartingaleUniformError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedMixedMartingaleEnergyGridError (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let A:= -2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)).re
    let B:=asepFiniteRangePhysicalMixedTagMean D ρ hρ hρ1 p i V g
    ∃K:ℝ,0≤K∧∀n:ℕ,∀d:NNReal,0<d→(16*(∑i∈D,p i))*(d:ℝ)≤1/2→
      |(∫a,asepFiniteRangeMarkedCompensatedCount D p i ((n:NNReal)*d) a*asepFiniteRangeMarkedEnvMartingale D ρ p V g ((n:NNReal)*d) a ∂μ)-B*(n:ℝ)*(d:ℝ)|≤
      ε * |A| *(n:ℝ)*(d:ℝ)+K*(n:ℝ)*(d:ℝ)^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let A:ℝ:= -2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)).re
  let B:=asepFiniteRangePhysicalMixedTagMean D ρ hρ hρ1 p i V g
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  let N:=asepFiniteRangeMarkedCompensatedCount D p i
  obtain ⟨K,hK,HK⟩:=asepFiniteRangeMarkedMixedMartingaleUniformError D hD ρ hρ hρ1 p hp hpos i V g hG hReal ε hε
  refine ⟨K,hK,?_⟩
  intro n d hd hsmall
  induction n with
  | zero =>
      simp [asepFiniteRangeMarkedEnvMartingale,asepFiniteRangeMarkedAdaptedSupIntegral]
  | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,asepFiniteRangeMarkedMixedMartingaleEnergyAdd D ρ hρ hρ1 p hp hpos i V g hG]
      let s:NNReal:=(n:NNReal)*d
      let E:=∫a,N s a*M s a ∂μ
      let I:=∫a,asepFiniteRangeMarkedCompensatedIncrement D p i s d a*asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂μ
      have H:=HK s d hd hsmall
      change |I-B*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2 at H
      change |E+I-B*((n:ℝ)+1)*(d:ℝ)|≤_
      have he:E+I-B*((n:ℝ)+1)*(d:ℝ)=(E-B*(n:ℝ)*(d:ℝ))+(I-B*(d:ℝ)):=by ring
      rw [he]
      have HI:=add_le_add ih H
      apply (abs_add_le _ _).trans
      exact HI.trans_eq (by ring)

theorem asepFiniteRangeMarkedMixedMartingaleExactEnergy (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    (∫a,asepFiniteRangeMarkedCompensatedCount D p i T a*asepFiniteRangeMarkedEnvMartingale D ρ p V g T a
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=(T:ℝ)*asepFiniteRangePhysicalMixedTagMean D ρ hρ hρ1 p i V g:=by
  by_cases hT:T=0
  · subst T
    simp [asepFiniteRangeMarkedEnvMartingale,asepFiniteRangeMarkedAdaptedSupIntegral]
  have hT':0<T:=lt_of_le_of_ne (zero_le _) (Ne.symm hT)
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let A:ℝ:= -2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)).re
  let B:=asepFiniteRangePhysicalMixedTagMean D ρ hρ hρ1 p i V g
  let E:=∫a,asepFiniteRangeMarkedCompensatedCount D p i T a*asepFiniteRangeMarkedEnvMartingale D ρ p V g T a ∂μ
  have hB:∀ε:ℝ,0<ε→|E-B*(T:ℝ)|≤ε * |A| *(T:ℝ):=by
    intro ε hε
    obtain ⟨K,hK,HK⟩:=asepFiniteRangeMarkedMixedMartingaleEnergyGridError D hD ρ hρ hρ1 p hp hpos i V g hG hReal ε hε
    have Hsmall:Tendsto (fun n:ℕ=>(16*(∑i∈D,p i))*(T:ℝ)/((n:ℝ)+1)) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have HE:∀ᶠn:ℕ in atTop,|E-B*(T:ℝ)|≤ε * |A| *(T:ℝ)+(K*(T:ℝ)^2)/((n:ℝ)+1):=by
      filter_upwards [Hsmall.eventually (eventually_lt_nhds (by norm_num:0<(1/2:ℝ)))] with n hn
      let d:NNReal:=T/(n+1:NNReal)
      have hn':0<((n:NNReal)+1):=by positivity
      have hd:(n+1:NNReal)*d=T:=by unfold d;field_simp
      have hd':0<d:=div_pos hT' hn'
      have hD:(d:ℝ)=(T:ℝ)/((n:ℝ)+1):=by unfold d;push_cast;rfl
      have hsmall:(16*(∑i∈D,p i))*(d:ℝ)≤1/2:=by rw [hD,←mul_div_assoc];exact hn.le
      have H:=HK (n+1) d hd' hsmall
      rw [Nat.cast_succ,Nat.cast_succ,hd] at H
      change |E-B*((n:ℝ)+1)*(d:ℝ)|≤ε * |A| *((n:ℝ)+1)*(d:ℝ)+K*((n:ℝ)+1)*(d:ℝ)^2 at H
      rw [hD] at H
      have hn0:((n:ℝ)+1)≠0:=by positivity
      have h1:B*((n:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))=B*(T:ℝ):=by field_simp
      have h2:ε * |A| *((n:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))=ε * |A| *(T:ℝ):=by field_simp
      have h3:K*((n:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))^2=(K*(T:ℝ)^2)/((n:ℝ)+1):=by field_simp
      rwa [h1,h2,h3] at H
    have Hlim:Tendsto (fun n:ℕ=>ε * |A| *(T:ℝ)+(K*(T:ℝ)^2)/((n:ℝ)+1)) atTop (𝓝 (ε * |A| *(T:ℝ))) :=by
      have H:Tendsto (fun n:ℕ=>(K*(T:ℝ)^2)/((n:ℝ)+1)) atTop (𝓝 0):=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa only [add_zero] using tendsto_const_nhds.add H
    exact ge_of_tendsto Hlim HE
  have h0:|E-B*(T:ℝ)|=0 :=by
    by_contra hn
    have hpos':0 < |E-B*(T:ℝ)| :=lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
    let ε:=|E-B*(T:ℝ)|/(|A| *(T:ℝ)+1)
    have hε:0<ε:=div_pos hpos' (by positivity)
    have H:=hB ε hε
    have H': ε*(|A| *(T:ℝ)+1)=|E-B*(T:ℝ)|:=by dsimp [ε];field_simp
    nlinarith
  change E=(T:ℝ)*B
  rw [mul_comm]
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

#print axioms asepFiniteRangeMarkedMixedMartingaleEnergyGridError
#print axioms asepFiniteRangeMarkedMixedMartingaleExactEnergy
end
end ASEPTwoPin
