import ASEP1DGapVacancyEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def markedFiniteEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (R:ℤ) (F:(ℤ→Bool)→ℝ):ℝ:=
  ∑z∈S,p z*∑u∈Finset.Icc (-R) R,∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1
theorem markedArrowCost_integral_nonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (F:(ℤ→Bool)→ℝ):
    0≤∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1:=integral_nonneg fun η=>sq_nonneg _
theorem markedFiniteEnergy_dominates (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R:ℤ)
    (F:(ℤ→Bool)→ℝ) (u z:ℤ) (hz:z∈S) (hu:|u|≤R):
    p z*(∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1)≤markedFiniteEnergy ρ hρ hρ1 S p R F:=by
  unfold markedFiniteEnergy
  calc
    _≤p z*(∑v∈Finset.Icc (-R) R,∫η,markedArrowCost v z F η ∂palmMeasure ρ hρ hρ1):=mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f:=fun v=>∫η,markedArrowCost v z F η ∂palmMeasure ρ hρ hρ1) (fun v hv=>markedArrowCost_integral_nonneg ρ hρ hρ1 v z F) (by rw [Finset.mem_Icc];exact abs_le.mp hu)) (hp z)
    _≤_:=Finset.single_le_sum (f:=fun z=>p z*(∑v∈Finset.Icc (-R) R,∫η,markedArrowCost v z F η ∂palmMeasure ρ hρ hρ1))
      (fun z hz=>mul_nonneg (hp z) (Finset.sum_nonneg fun v hv=>markedArrowCost_integral_nonneg ρ hρ hρ1 v z F)) hz
theorem gapVacancyEnergy_le_markedFiniteEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℤ) (hR:2≤R) (δ:ℝ) (hδ:0<δ)
    (h1:(1:ℤ)∈S) (hn1:(-1:ℤ)∈S) (h2:(2:ℤ)∈S) (hn2:(-2:ℤ)∈S)
    (hp1:δ≤p 1) (hpn1:δ≤p (-1)) (hp2:δ≤p 2) (hpn2:δ≤p (-2))
    (F:(ℤ→ℕ)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀g,|F g|≤C):
    δ*(∫g,gapVacancyWeight g*(F (gapShift 1 g)-F g)^2 ∂gapIntegerMeasure ρ hρ hρ1)≤18*markedFiniteEnergy ρ hρ hρ1 S p R (F ∘ gapSequence):=by
  let G:=F ∘ gapSequence
  let E:=markedFiniteEnergy ρ hρ hρ1 S p R G
  let J:=fun u z=>∫η,markedArrowCost u z G η ∂palmMeasure ρ hρ hρ1
  have H1:=tagVacancyLoopLeft_energy ρ hρ hρ1 G (hF.comp gapSequence_measurable) C (fun η=>hC _)
  have H2:=tagVacancyLoopRight_energy ρ hρ hρ1 G (hF.comp gapSequence_measurable) C (fun η=>hC _)
  rw [gapVacancyEnergy_identity ρ hρ hρ1 F hF C hC]
  have H(u z:ℤ)(hz:z∈S)(hu:|u|≤R)(hP:δ≤p z):δ*J u z≤E:=(mul_le_mul_of_nonneg_right hP (markedArrowCost_integral_nonneg ρ hρ hρ1 u z G)).trans
    (markedFiniteEnergy_dominates ρ hρ hρ1 S p hp R G u z hz hu)
  have A1:=H 1 (-2) hn2 (by norm_num;omega) hpn2
  have A2:=H 0 1 h1 (by norm_num;omega) hp1
  have A3:=H (-2) 1 h1 (by norm_num;omega) hp1
  have A4:=H 0 2 h2 (by norm_num;omega) hp2
  have A5:=H (-1) (-1) hn1 (by norm_num;omega) hpn1
  have A6:=H 0 (-1) hn1 (by norm_num;omega) hpn1
  change (∫η in tagVacancyPatternLeft,adjacentAnchorCost G η ∂palmMeasure ρ hρ hρ1)≤3*(J 1 (-2)+J 0 1+J (-2) 1) at H1
  change (∫η in tagVacancyPatternRight,adjacentAnchorCost G η ∂palmMeasure ρ hρ hρ1)≤3*(J 0 2+J (-1) (-1)+J 0 (-1)) at H2
  change δ*((∫η in tagVacancyPatternLeft,adjacentAnchorCost G η ∂palmMeasure ρ hρ hρ1)+(∫η in tagVacancyPatternRight,adjacentAnchorCost G η ∂palmMeasure ρ hρ hρ1))≤18*E
  have B1:=mul_le_mul_of_nonneg_left H1 hδ.le
  have B2:=mul_le_mul_of_nonneg_left H2 hδ.le
  linarith
#print axioms markedArrowCost_integral_nonneg
#print axioms markedFiniteEnergy_dominates
#print axioms gapVacancyEnergy_le_markedFiniteEnergy
end
end ASEP1D
