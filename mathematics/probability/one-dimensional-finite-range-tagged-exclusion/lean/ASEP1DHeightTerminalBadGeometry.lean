import ASEP1DActualPhysicalGridTight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def heightTerminalInterval (y:ℤ) (n:ℕ) (positive:Bool):Finset ℤ:=
  if positive then Finset.Ioc y (y+(n:ℤ)) else Finset.Ioc (y-(n:ℤ)) y
def heightTerminalBad (ρ:ℝ) (y:ℤ) (n:ℕ) (positive:Bool):Set (ℤ→Bool):=
  {η|ρ*(n:ℝ)/4< |∑x∈heightTerminalInterval y n positive,labCenteredOcc ρ η x|}
theorem heightTerminalBad_measurable (ρ:ℝ) (y:ℤ) (n:ℕ) (positive:Bool):MeasurableSet (heightTerminalBad ρ y n positive):=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp (initialCenteredSum_measurable ρ _))
theorem heightTerminalInterval_card (y:ℤ) (n:ℕ) (positive:Bool):(heightTerminalInterval y n positive).card=n:=by
  unfold heightTerminalInterval
  split_ifs <;> rw [Int.card_Ioc] <;> omega
theorem heightTerminalBad_tail (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (y:ℤ) (n:ℕ) (positive:Bool):
    palmMeasure ρ hρ hρ1 (heightTerminalBad ρ y n positive)≤ENNReal.ofReal (2*Real.exp (-(ρ^2/64)*(n:ℝ))):=by
  have H:=labCenteredExp_absTail ρ hρ hρ1 (heightTerminalInterval y n positive) (ρ/8) (ρ*(n:ℝ)/4) (by positivity) (by linarith)
  apply (measure_mono (t:={η|ρ*(n:ℝ)/4≤|∑x∈heightTerminalInterval y n positive,labCenteredOcc ρ η x|}) (fun η h=>show ρ*(n:ℝ)/4≤|∑x∈heightTerminalInterval y n positive,labCenteredOcc ρ η x| from le_of_lt h)).trans
  apply H.trans
  rw [heightTerminalInterval_card]
  apply ENNReal.ofReal_le_ofReal
  have e:(n:ℝ)*(ρ/8)^2-ρ/8*(ρ*(n:ℝ)/4)=-(ρ^2/64)*(n:ℝ):=by ring
  rw [e]
theorem heightTerminalBad_pathTail (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (y:ℤ) (n:ℕ) (positive:Bool):
    (pathLaw S ρ hρ hρ1 p hp) {ω|actualLabOccupation S ω t∈heightTerminalBad ρ y n positive}≤
      ENNReal.ofReal ρ⁻¹*ENNReal.ofReal (2*Real.exp (-(ρ^2/64)*(n:ℝ))):=by
  have H:ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {ω|actualLabOccupation S ω t∈heightTerminalBad ρ y n positive}≤_ :=
    (particleLab_fixedTimeEventDominated S hS hSym ρ hρ hρ1 p hp hpos t _ (heightTerminalBad_measurable ρ y n positive)).trans (heightTerminalBad_tail ρ hρ hρ1 y n positive)
  have H1:=mul_le_mul_left' H (ENNReal.ofReal ρ)⁻¹
  rw [←mul_assoc,ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hρ)) ENNReal.ofReal_ne_top,one_mul] at H1
  rw [ENNReal.ofReal_inv_of_pos hρ]
  exact H1
theorem heightTerminalSpatialBoundAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀y:ℤ,∀n:ℕ,∀positive:Bool,
      |actualCenteredHeight S ρ p ω (if positive then y+(n:ℤ) else y-(n:ℤ)) t-actualCenteredHeight S ρ p ω y t|=
        |∑x∈heightTerminalInterval y n positive,labCenteredOcc ρ (actualLabOccupation S ω t) x|:=by
  filter_upwards [actualHeightSpatial_sumAE S hS ρ hρ hρ1 p hp] with ω h
  intro t y n positive
  cases positive
  · have J:=h (y-(n:ℤ)) y (by omega) t
    simp only [Bool.false_eq_true,if_false,heightTerminalInterval]
    rw [abs_sub_comm,J,abs_neg]
  · have J:=h y (y+(n:ℤ)) (by omega) t
    simp only [if_true,heightTerminalInterval]
    rw [J,abs_neg]
#print axioms heightTerminalBad_measurable
#print axioms heightTerminalInterval_card
#print axioms heightTerminalBad_tail
#print axioms heightTerminalBad_pathTail
#print axioms heightTerminalSpatialBoundAE
end
end ASEP1D
