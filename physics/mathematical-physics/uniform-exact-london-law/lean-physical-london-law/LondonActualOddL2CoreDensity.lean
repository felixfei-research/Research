import LondonActualOddL2Reflection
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

def londonRawOddProject (side:Bool)(φ:E×E→ℝ):E×E→ℝ:=(1/2:ℝ) • (φ-φ∘londonPairFlip side)

lemma london_raw_odd_project_memLp (side:Bool)(φ:E×E→ℝ)(hφ:MemLp φ 2 (μ.prod μ)):
    MemLp (londonRawOddProject side φ) 2 (μ.prod μ):=
  (hφ.sub (hφ.comp_measurePreserving (london_pair_flip_preserving μ side))).const_smul _

lemma london_l2_project_raw (side:Bool)(φ:E×E→ℝ)(hφ:MemLp φ 2 (μ.prod μ)):
    londonL2OddProjection μ side (hφ.toLp φ)=(london_raw_odd_project_memLp μ side φ hφ).toLp (londonRawOddProject side φ):=by
  rw [london_l2_odd_projection_apply,london_l2_flip_toLp]
  unfold londonRawOddProject
  rw [MemLp.toLp_const_smul]
  rw [MemLp.toLp_sub]
  exact hφ.sub (hφ.comp_measurePreserving (london_pair_flip_preserving μ side))

def londonRawOddPairProject (φ:E×E→ℝ):E×E→ℝ:=londonRawOddProject false (londonRawOddProject true φ)

lemma london_raw_odd_pair_project_formula (φ:E×E→ℝ)(x z:E):
    londonRawOddPairProject φ (x,z)=(φ (x,z)-φ (-x,z)-φ (x,-z)+φ (-x,-z))/4:=by
  unfold londonRawOddPairProject londonRawOddProject londonPairFlip
  simp [Pi.smul_apply,Pi.sub_apply,Function.comp_apply,smul_eq_mul]
  ring

lemma london_raw_odd_project_smooth (side:Bool)(φ:E×E→ℝ)(hφ:ContDiff ℝ 1 φ):ContDiff ℝ 1 (londonRawOddProject side φ):=by
  have H:ContDiff ℝ 1 (londonPairFlip (E:=E) side):=by
    cases side
    · exact contDiff_fst.prodMk contDiff_snd.neg
    · exact contDiff_fst.neg.prodMk contDiff_snd
  exact contDiff_const.smul (hφ.sub (hφ.comp H))

/-- Actual compact smooth odd/odd orbital obtained by the two true
inversion-odd projections. No parity or smoothness assumption on
its starting compact test beyond C1. -/
def londonCompactOddProject (φ:E×E→ℝ)(hφ:ContDiff ℝ 1 φ)(hSupp:HasCompactSupport φ):LondonCompactOddPair E:=by
  let R0:=Classical.choose (hSupp.isCompact.isBounded.subset_closedBall (0:E×E))
  have hR0:=Classical.choose_spec (hSupp.isCompact.isBounded.subset_closedBall (0:E×E))
  let R:=max 1 (R0+1)
  have hR:0<R:=zero_lt_one.trans_le (le_max_left _ _)
  have hR0lt:R0<R:=lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hS:∀p:E×E,R≤‖p‖→φ p=0:=by
    intro p hp
    by_contra h
    have H:=hR0 (subset_tsupport φ (Function.mem_support.mpr h))
    rw [mem_closedBall,dist_zero_right] at H
    linarith only [H,hp,hR0lt]
  let f:=londonRawOddPairProject φ
  refine { wave := fun x z=>f (x,z)
           smooth := london_raw_odd_project_smooth false _ (london_raw_odd_project_smooth true φ hφ)
           oddLeft := ?_
           oddRight := ?_
           radius := R
           radius_nonneg := hR.le
           suppL := ?_
           suppR := ?_ }
  · intro x z;unfold f;rw [london_raw_odd_pair_project_formula,london_raw_odd_pair_project_formula,neg_neg];ring
  · intro x z;unfold f;rw [london_raw_odd_pair_project_formula,london_raw_odd_pair_project_formula,neg_neg];ring
  · intro x z hx
    unfold f
    rw [london_raw_odd_pair_project_formula]
    rw [hS (x,z) (hx.trans (norm_fst_le (x,z))),hS (-x,z) (by exact hx.trans (by simpa only [norm_neg] using norm_fst_le (-x,z))),
      hS (x,-z) (hx.trans (norm_fst_le (x,-z))),hS (-x,-z) (by exact hx.trans (by simpa only [norm_neg] using norm_fst_le (-x,-z)))]
    norm_num
  · intro x z hz
    unfold f
    rw [london_raw_odd_pair_project_formula]
    rw [hS (x,z) (hz.trans (norm_snd_le (x,z))),hS (-x,z) (hz.trans (norm_snd_le (-x,z))),
      hS (x,-z) (by exact hz.trans (by simpa only [norm_neg] using norm_snd_le (x,-z))),
      hS (-x,-z) (by exact hz.trans (by simpa only [norm_neg] using norm_snd_le (-x,-z)))]
    norm_num

lemma london_compact_odd_project_read (φ:E×E→ℝ)(hφ:ContDiff ℝ 1 φ)(hSupp:HasCompactSupport φ)(x z:E):
    (londonCompactOddProject φ hφ hSupp).wave x z=londonRawOddPairProject φ (x,z):=rfl

/-- Actual compact odd/odd physical core is dense in the odd-odd L²
sector, by true compact smooth test density and the two norm
nonexpanding physical parity projections. -/
theorem actual_london_odd_pair_l2_core_dense (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (F:Lp ℝ 2 (μ.prod μ))(hF:londonL2IsOddPair μ F){ε:ℝ}(hε:0<ε):
    ∃ψ:LondonCompactOddPair E,‖F-londonCorePairLp μ hDim b ψ‖<ε:=by
  have hReg:(μ.prod μ).Regular:=inferInstance
  obtain ⟨φ,hφ,hSupp,hφLp,hNear⟩:=actual_london_smooth_compact_L2_dense (μ.prod μ) F ε hε
  let ψ:=londonCompactOddProject φ hφ hSupp
  let P:=londonL2OddProjection μ true
  let Q:=londonL2OddProjection μ false
  have hP:MemLp (londonRawOddProject true φ) 2 (μ.prod μ):=london_raw_odd_project_memLp μ true φ hφLp
  have hQ:MemLp (londonRawOddPairProject φ) 2 (μ.prod μ):=london_raw_odd_project_memLp μ false (londonRawOddProject true φ) hP
  have hRead:londonCorePairLp μ hDim b ψ=Q (P (hφLp.toLp φ)):=by
    unfold P Q
    rw [london_l2_project_raw,london_l2_project_raw]
    apply Lp.ext
    unfold londonCorePairLp
    filter_upwards [(actual_london_smooth_compact_pair_form_domain μ hDim ψ.wave ψ.smooth ψ.radius_nonneg ψ.suppL ψ.suppR b).1.coeFn_toLp,hQ.coeFn_toLp] with p hp hq
    rw [hp]
    change ψ.wave p.1 p.2= (hQ.toLp (londonRawOddPairProject φ)) p
    rw [hq,london_compact_odd_project_read]
  refine ⟨ψ,?_⟩
  rw [hRead]
  have hFixP:P F=F:=london_l2_odd_projection_fixed μ F hF true
  have hFixQ:Q F=F:=london_l2_odd_projection_fixed μ F hF false
  have H:F-Q (P (hφLp.toLp φ))=Q (P (F-hφLp.toLp φ)):=by rw [map_sub,map_sub,hFixP,hFixQ]
  rw [H]
  exact ((london_l2_odd_projection_contract μ false (P (F-hφLp.toLp φ))).trans (london_l2_odd_projection_contract μ true (F-hφLp.toLp φ))).trans_lt hNear

#print axioms actual_london_odd_pair_l2_core_dense
end
end LondonLower
