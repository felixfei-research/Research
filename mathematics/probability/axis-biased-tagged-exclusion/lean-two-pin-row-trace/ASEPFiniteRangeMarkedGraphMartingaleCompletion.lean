import ASEPFiniteRangeMarkedGraphMartingaleL2
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeMarkedCylinderMartingaleEnergyCauchy (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (T:NNReal)
    (hC:∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),asepFiniteRangeCylinderGeneratorLp ρ D p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)))<ε):
    CauchySeq (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T):=by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,HN⟩:=hC (ε^2/(2*(T:ℝ)+1)) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn
  have H:=asepFiniteRangeMarkedCylinderMartingaleL2Distance D hD ρ hρ hρ1 p hp hpos _ _ _ _ (hg m) (hg n) (hReal m) (hReal n) T
  dsimp only at H
  let q:=actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),asepFiniteRangeCylinderGeneratorLp ρ D p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)))
  have hq:q<ε^2/(2*(T:ℝ)+1):=HN m hm n hn
  have hE:2*(T:ℝ)*q<ε^2:=by
    have hD:0<2*(T:ℝ)+1:=by positivity
    have Hq: (2*(T:ℝ)+1)*q<ε^2:=by linarith [(lt_div_iff₀ hD).mp hq]
    by_cases hb:0≤q
    · linarith
    · have hh:2*(T:ℝ)*q≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hb)
      exact hh.trans_lt (sq_pos_of_pos hε)
  rw [dist_eq_norm]
  change ‖_ - _‖<ε
  have Hsq:‖asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V m) (g m) T-
      asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T‖^2<ε^2:=H.trans_lt hE
  nlinarith [norm_nonneg (asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V m) (g m) T-
      asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T)]

theorem asepFiniteRangeMarkedCylinderMartingaleEnergyCompletion (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hC:∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),asepFiniteRangeCylinderGeneratorLp ρ D p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)))<ε)
    (T:NNReal):
    ∃M:Lp ℝ 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 M):=
  cauchySeq_tendsto_of_complete (asepFiniteRangeMarkedCylinderMartingaleEnergyCauchy D hD ρ hρ hρ1 p hp hpos V g hg hReal T hC)

#print axioms asepFiniteRangeMarkedCylinderMartingaleEnergyCauchy
#print axioms asepFiniteRangeMarkedCylinderMartingaleEnergyCompletion
end
end ASEPTwoPin
