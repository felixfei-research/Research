import ASEPFiniteRangeMarkedEnvironmentEnergyUniformError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedEnvMartingaleExactEnergy (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let f:=actualPalmCylinderLp V g hG
    let Lf:=asepFiniteRangeCylinderGeneratorLp ρ D p V g hG
    (∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g T a)^2 ∂μ)=
      (-2*(inner ℂ f Lf).re)*(T:ℝ):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let A:ℝ:= -2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)).re
  let E:=∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g T a)^2 ∂μ
  have hB:∀ε:ℝ,0<ε→|E-A*(T:ℝ)|≤ε * |A| *(T:ℝ):=by
    intro ε hε
    obtain ⟨K,hK,HK⟩:=asepFiniteRangeMarkedEnvMartingaleEnergyGridError D hD ρ hρ hρ1 p hp hpos V g hG hReal ε hε
    have HE:∀n:ℕ,|E-A*(T:ℝ)|≤ε * |A| *(T:ℝ)+(K*(T:ℝ)^2)/((n:ℝ)+1):=by
      intro n
      let d:NNReal:=T/(n+1:NNReal)
      have hn:0<((n:NNReal)+1):=by positivity
      have hd:(n+1:NNReal)*d=T:=by unfold d;field_simp
      have H:=HK (n+1) d
      rw [Nat.cast_succ,Nat.cast_succ,hd] at H
      change |E-A*((n:ℝ)+1)*(d:ℝ)|≤ε * |A| *((n:ℝ)+1)*(d:ℝ)+K*((n:ℝ)+1)*(d:ℝ)^2 at H
      have hD:(d:ℝ)=(T:ℝ)/((n:ℝ)+1):=by unfold d;push_cast;rfl
      rw [hD] at H
      have hn':((n:ℝ)+1)≠0:=by positivity
      have h1:A*((n:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))=A*(T:ℝ):=by field_simp
      have h2:ε * |A| *((n:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))=ε * |A| *(T:ℝ):=by field_simp
      have h3:K*((n:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))^2=(K*(T:ℝ)^2)/((n:ℝ)+1):=by field_simp
      rwa [h1,h2,h3] at H
    have Hlim:Tendsto (fun n:ℕ=>ε * |A| *(T:ℝ)+(K*(T:ℝ)^2)/((n:ℝ)+1)) atTop (𝓝 (ε * |A| *(T:ℝ))) :=by
      have H:Tendsto (fun n:ℕ=>(K*(T:ℝ)^2)/((n:ℝ)+1)) atTop (𝓝 0):=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa only [add_zero] using tendsto_const_nhds.add H
    exact ge_of_tendsto Hlim (Eventually.of_forall HE)
  have h0:|E-A*(T:ℝ)|=0 :=by
    by_contra hn
    have hpos':0 < |E-A*(T:ℝ)| :=lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
    let ε:=|E-A*(T:ℝ)|/(|A| *(T:ℝ)+1)
    have hε:0<ε:=div_pos hpos' (by positivity)
    have H:=hB ε hε
    have H': ε*(|A| *(T:ℝ)+1)=|E-A*(T:ℝ)|:=by dsimp [ε];field_simp
    nlinarith
  change E=A*(T:ℝ)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

theorem asepFiniteRangeMarkedEnvMartingaleArrowNormEnergy (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hG,asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)
    let hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=
      (asepFiniteRangeCylinderGraph ρ D p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hG,rfl⟩)
    (∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g T a)^2 ∂μ)=
      (T:ℝ)*‖asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos q hq‖^2:=by
  dsimp only
  rw [asepFiniteRangeMarkedEnvMartingaleExactEnergy D hD ρ hρ hρ1 p hp hpos V g hG hReal T]
  rw [asepFiniteRangeArrowGradientCylinderNormExact ρ hρ hρ1 D hD p hp hpos V g hG]
  unfold actualPalmGraphEnergy
  dsimp only
  ring

#print axioms asepFiniteRangeMarkedEnvMartingaleExactEnergy
#print axioms asepFiniteRangeMarkedEnvMartingaleArrowNormEnergy
end
end ASEPTwoPin
