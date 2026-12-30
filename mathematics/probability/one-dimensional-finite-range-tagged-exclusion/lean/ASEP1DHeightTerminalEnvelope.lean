import ASEP1DHeightTerminalBadGeometry
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
def heightTerminalBadEither (ρ:ℝ) (y:ℤ) (n:ℕ):Set (ℤ→Bool):=heightTerminalBad ρ y n true∪heightTerminalBad ρ y n false
def heightTerminalEnvelopeSq (ρ:ℝ) (y:ℤ) (η:ℤ→Bool):ENNReal:=
  ∑'n:ℕ,(heightTerminalBadEither ρ y n).indicator (fun _=>ENNReal.ofReal ((n:ℝ)^2)) η
def heightTerminalEnvelope (ρ:ℝ) (y:ℤ) (η:ℤ→Bool):ℝ:=Real.sqrt (heightTerminalEnvelopeSq ρ y η).toReal
theorem heightTerminalBadEither_measurable (ρ:ℝ) (y:ℤ) (n:ℕ):MeasurableSet (heightTerminalBadEither ρ y n):=
  (heightTerminalBad_measurable ρ y n true).union (heightTerminalBad_measurable ρ y n false)
theorem heightTerminalEnvelopeSq_measurable (ρ:ℝ) (y:ℤ):Measurable (heightTerminalEnvelopeSq ρ y):=
  Measurable.ennreal_tsum fun n=>(measurable_const.indicator (heightTerminalBadEither_measurable ρ y n))
theorem heightTerminalEnvelope_measurable (ρ:ℝ) (y:ℤ):Measurable (heightTerminalEnvelope ρ y):=
  Real.continuous_sqrt.measurable.comp (ENNReal.measurable_toReal.comp (heightTerminalEnvelopeSq_measurable ρ y))
def heightTerminalEnvelopeMomentBound (ρ:ℝ):ℝ:=∑'n:ℕ,4/ρ*(n:ℝ)^2*Real.exp (-(ρ^2/64)*(n:ℝ))
theorem heightTerminalEnvelopeMoment_summable (ρ:ℝ) (hρ:0<ρ):Summable (fun n:ℕ=>4/ρ*(n:ℝ)^2*Real.exp (-(ρ^2/64)*(n:ℝ))):=by
  have hR:‖Real.exp (-(ρ^2/64))‖<1:=by rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),Real.exp_lt_one_iff];nlinarith
  have H:Summable (fun n:ℕ=>(n:ℝ)^2*(Real.exp (-(ρ^2/64)))^n):=summable_pow_mul_geometric_of_norm_lt_one 2 hR
  apply (H.mul_left (4/ρ)).congr
  intro n
  rw [←Real.exp_nat_mul]
  rw [show (n:ℝ)*(-(ρ^2/64))=-(ρ^2/64)*(n:ℝ) by ring]
  ring
theorem heightTerminalEnvelope_lintegral (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (y:ℤ):
    (∫⁻ω,heightTerminalEnvelopeSq ρ y (actualLabOccupation S ω t)∂pathLaw S ρ hρ hρ1 p hp)≤ENNReal.ofReal (heightTerminalEnvelopeMomentBound ρ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=fun n:ℕ=>{ω|actualLabOccupation S ω t∈heightTerminalBadEither ρ y n}
  have hE(n:ℕ):MeasurableSet (E n):=(labOccupation_measurable S t) (heightTerminalBadEither_measurable ρ y n)
  have hF(n:ℕ):Measurable ((E n).indicator (fun _=>ENNReal.ofReal ((n:ℝ)^2))):=measurable_const.indicator (hE n)
  have hEq(ω:_):heightTerminalEnvelopeSq ρ y (actualLabOccupation S ω t)=∑'n:ℕ,(E n).indicator (fun _=>ENNReal.ofReal ((n:ℝ)^2)) ω:=by
    unfold heightTerminalEnvelopeSq
    congr 1
  simp_rw [hEq,lintegral_tsum (fun n=>(hF n).aemeasurable),lintegral_indicator (hE _),lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  unfold heightTerminalEnvelopeMomentBound
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) (heightTerminalEnvelopeMoment_summable ρ hρ)]
  apply ENNReal.tsum_le_tsum
  intro n
  have H1:=heightTerminalBad_pathTail S hS hSym ρ hρ hρ1 p hp hpos t y n true
  have H2:=heightTerminalBad_pathTail S hS hSym ρ hρ hρ1 p hp hpos t y n false
  have hUnion:μ (E n)≤ENNReal.ofReal (4/ρ*Real.exp (-(ρ^2/64)*(n:ℝ))):=by
    apply (measure_union_le _ _).trans
    apply (add_le_add H1 H2).trans_eq
    rw [←mul_add,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  apply (mul_le_mul_left' hUnion _).trans_eq
  rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring
theorem heightTerminalEnvelope_finiteAE (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (y:ℤ):
    ∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,heightTerminalEnvelopeSq ρ y (actualLabOccupation S ω t)<⊤:=by
  apply ae_lt_top ((heightTerminalEnvelopeSq_measurable ρ y).comp (labOccupation_measurable S t))
  exact ne_of_lt ((heightTerminalEnvelope_lintegral S hS hSym ρ hρ hρ1 p hp hpos t y).trans_lt ENNReal.ofReal_lt_top)
theorem heightTerminalEnvelope_dom (ρ:ℝ) (y:ℤ) (η:ℤ→Bool) (hFin:heightTerminalEnvelopeSq ρ y η<⊤) (n:ℕ) (positive:Bool)
    (hBad:η∈heightTerminalBad ρ y n positive):(n:ℝ)≤heightTerminalEnvelope ρ y η:=by
  have hE:η∈heightTerminalBadEither ρ y n:=by cases positive;exact Or.inr hBad;exact Or.inl hBad
  have H:=ENNReal.le_tsum (f:=fun n=>(heightTerminalBadEither ρ y n).indicator (fun _=>ENNReal.ofReal ((n:ℝ)^2)) η) n
  rw [Set.indicator_of_mem hE] at H
  have H1:=ENNReal.toReal_mono hFin.ne H
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at H1
  unfold heightTerminalEnvelope
  exact (Real.le_sqrt (Nat.cast_nonneg _) ENNReal.toReal_nonneg).mpr H1
#print axioms heightTerminalEnvelopeSq_measurable
#print axioms heightTerminalEnvelope_measurable
#print axioms heightTerminalEnvelopeMoment_summable
#print axioms heightTerminalEnvelope_lintegral
#print axioms heightTerminalEnvelope_finiteAE
#print axioms heightTerminalEnvelope_dom
end
end ASEP1D
