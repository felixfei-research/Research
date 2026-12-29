import ASEPActualPalmMarkedEnvironmentEnergyUniformError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedEnvMartingaleExactEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let f:=actualPalmCylinderLp V g hG
    let Lf:=actualPalmCylinderGeneratorLp ρ p V g hG
    (∫a,(actualPalmMarkedEnvMartingale ρ p V g T a)^2 ∂μ)=
      (-2*(inner ℂ f Lf).re)*(T:ℝ):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let A:ℝ:= -2*(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re
  let E:=∫a,(actualPalmMarkedEnvMartingale ρ p V g T a)^2 ∂μ
  have hB:∀ε:ℝ,0<ε→|E-A*(T:ℝ)|≤ε * |A| *(T:ℝ):=by
    intro ε hε
    obtain ⟨K,hK,HK⟩:=actualPalmMarkedEnvMartingaleEnergyGridError ρ hρ hρ1 p hp hpos V g hG hReal ε hε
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

theorem actualPalmMarkedEnvMartingaleArrowNormEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hG,actualPalmCylinderGeneratorLp ρ p V g hG)
    let hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure:=
      (actualPalmCylinderGraph ρ p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hG,rfl⟩)
    (∫a,(actualPalmMarkedEnvMartingale ρ p V g T a)^2 ∂μ)=
      (T:ℝ)*‖actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos q hq‖^2:=by
  dsimp only
  rw [actualPalmMarkedEnvMartingaleExactEnergy ρ hρ hρ1 p hp hpos V g hG hReal T]
  rw [actualPalmArrowGradientCylinderNormExact ρ hρ hρ1 p hp hpos V g hG]
  unfold actualPalmGraphEnergy
  dsimp only
  ring

#print axioms actualPalmMarkedEnvMartingaleExactEnergy
#print axioms actualPalmMarkedEnvMartingaleArrowNormEnergy
end
end ASEPTwoPin
