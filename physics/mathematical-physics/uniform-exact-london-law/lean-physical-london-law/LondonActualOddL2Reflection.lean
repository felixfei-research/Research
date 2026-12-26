import LondonActualClosedH1Graph
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {hDim:Module.finrank ℝ E=3}{b:OrthonormalBasis I ℝ E}

def londonPairFlip (side:Bool)(p:E×E):E×E:=if side then (-p.1,p.2) else (p.1,-p.2)

lemma london_pair_flip_preserving (side:Bool):MeasurePreserving (londonPairFlip (E:=E) side) (μ.prod μ) (μ.prod μ):=by
  cases side
  · exact (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg μ)
  · exact (Measure.measurePreserving_neg μ).prod (MeasurePreserving.id μ)

def londonL2Flip (side:Bool):Lp ℝ 2 (μ.prod μ)→ₗᵢ[ℝ] Lp ℝ 2 (μ.prod μ):=
  Lp.compMeasurePreservingₗᵢ ℝ (londonPairFlip side) (london_pair_flip_preserving μ side)

def londonL2OddProjection (side:Bool):Lp ℝ 2 (μ.prod μ)→L[ℝ] Lp ℝ 2 (μ.prod μ):=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ _-(londonL2Flip μ side).toContinuousLinearMap)

lemma london_l2_odd_projection_apply (side:Bool)(F:Lp ℝ 2 (μ.prod μ)):
    londonL2OddProjection μ side F=(1/2:ℝ) • (F-londonL2Flip μ side F):=rfl

lemma london_l2_odd_projection_contract (side:Bool)(F:Lp ℝ 2 (μ.prod μ)):
    ‖londonL2OddProjection μ side F‖≤‖F‖:=by
  rw [london_l2_odd_projection_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
  have H:=mul_le_mul_of_nonneg_left (norm_sub_le F (londonL2Flip μ side F)) (show 0≤(1/2:ℝ) by norm_num)
  rw [(londonL2Flip μ side).norm_map] at H
  linarith only [H]

def londonL2IsOddPair (F:Lp ℝ 2 (μ.prod μ)):Prop:=∀side:Bool,londonL2Flip μ side F= -F

lemma london_l2_odd_projection_fixed (F:Lp ℝ 2 (μ.prod μ))(hF:londonL2IsOddPair μ F)(side:Bool):londonL2OddProjection μ side F=F:=by
  rw [london_l2_odd_projection_apply,hF side]
  module

lemma london_l2_flip_toLp (side:Bool)(φ:E×E→ℝ)(hφ:MemLp φ 2 (μ.prod μ)):
    londonL2Flip μ side (hφ.toLp φ)=(hφ.comp_measurePreserving (london_pair_flip_preserving μ side)).toLp (φ ∘ londonPairFlip side):=
  Lp.toLp_compMeasurePreserving hφ (london_pair_flip_preserving μ side)

lemma london_l2_toLp_odd_pair (φ:E×E→ℝ)(hφ:MemLp φ 2 (μ.prod μ))
    (hL:∀x z:E,φ (-x,z)= -φ (x,z))(hR:∀x z:E,φ (x,-z)= -φ (x,z)):
    londonL2IsOddPair μ (hφ.toLp φ):=by
  intro side
  rw [london_l2_flip_toLp]
  apply Lp.ext
  filter_upwards [(hφ.comp_measurePreserving (london_pair_flip_preserving μ side)).coeFn_toLp,hφ.coeFn_toLp,Lp.coeFn_neg (hφ.toLp φ)] with p hp hq hN
  rw [hp,hN,Pi.neg_apply,hq]
  cases side
  · exact hR _ _
  · exact hL _ _

/-- Every completed physical wave has the actual odd-odd parity in
L², by continuity of both physical reflection maps. -/
theorem actual_london_completed_wave_odd_pair (u:LondonActualEnergyHilbert μ hDim b):
    londonL2IsOddPair μ (londonEnergyL2Embedding u):=by
  intro side
  let j:LondonActualEnergyHilbert μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=londonEnergyL2Embedding
  let e:LondonEnergyCarrier μ hDim b→ₗᵢ[ℝ] LondonActualEnergyHilbert μ hDim b:=londonEnergyCompletionEmbed
  let P:=londonL2Flip μ side
  have hDense:DenseRange e:=Completion.denseRange_coe
  have hClosed:IsClosed {v:LondonActualEnergyHilbert μ hDim b|P (j v)= -(j v)}:=
    isClosed_eq (P.continuous.comp j.continuous) j.continuous.neg
  refine hDense.induction_on u hClosed (fun f=>?_)
  rw [show j (e f)=londonCoreL2 f from london_energy_l2_embedding_core f]
  exact london_l2_toLp_odd_pair μ f.core.val (london_core_mass_memLp f.core) f.core.2.2.1 f.core.2.2.2.1 side

#print axioms actual_london_completed_wave_odd_pair
end
end LondonLower
