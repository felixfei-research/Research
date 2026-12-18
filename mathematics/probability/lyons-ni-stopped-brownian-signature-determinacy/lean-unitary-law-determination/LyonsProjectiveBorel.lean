import LyonsLawDetermination
import Mathlib.Analysis.Normed.Lp.lpSpace
noncomputable section
namespace LyonsTransport
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
variable {d : ℕ}
local notation "State" => SignatureState d
local notation "W" => List (Fin d)
local notation "L" => lp (fun _ : W => ℝ) 1

local instance : MeasurableSpace L := borel L
local instance : BorelSpace L := ⟨rfl⟩

instance : Fact ((1:ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

def weightedWords (R : ℕ) (q : State) : L :=
  ⟨fun w => q.val w * ((R+1:ℕ):ℝ)^w.length, by
    apply memℓp_gen
    simpa [norm_mul,abs_of_nonneg (show (0:ℝ)≤(R:ℝ)+1 by positivity)] using
      summable_word_majorant q.val ((entireProjective_iff _).mp q.property.1) (R+1) (by positivity)⟩

theorem weightedWords_dist_eq (R : ℕ) (q t : State) :
    dist (weightedWords R q) (weightedWords R t) =
      ∑' w : W, ‖q.val w-t.val w‖ * ((R+1:ℕ):ℝ)^w.length := by
  rw [dist_eq_norm,lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one,one_div,inv_one,Real.rpow_one,lp.coeFn_sub,Pi.sub_apply]
  apply tsum_congr
  intro w
  change ‖q.val w * ((R+1:ℕ):ℝ)^w.length-t.val w*((R+1:ℕ):ℝ)^w.length‖=_
  have h : ‖((R+1:ℕ):ℝ)‖=((R+1:ℕ):ℝ) :=
    Real.norm_of_nonneg (by exact_mod_cast Nat.zero_le (R+1))
  rw [← sub_mul,norm_mul,norm_pow,h]

def projectiveWordTopology (d : ℕ) : TopologicalSpace (SignatureState d) :=
  TopologicalSpace.induced (fun q : SignatureState d => fun R : ℕ => weightedWords R q) inferInstance

theorem measurable_weightedWords (R : ℕ) : Measurable (weightedWords (d:=d) R) := by
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset W))
    (f := fun s (q : State) => ∑ w ∈ s, lp.single 1 w (weightedWords R q w))
  · intro s
    have hc : Continuous (fun q : State => ∑ w ∈ s, lp.single 1 w (weightedWords R q w)) := by
      apply continuous_finset_sum
      intro w _
      exact ((lp.singleContinuousLinearMap ℝ (fun _ : W => ℝ) 1 w).continuous).comp
        (((continuous_apply w).comp continuous_subtype_val).mul continuous_const)
    exact hc.measurable
  · exact tendsto_pi_nhds.2 fun q => lp.hasSum_single (by simp) (weightedWords R q)

theorem continuous_word_in_projective (w : W) :
    @Continuous State ℝ (projectiveWordTopology d) _ (fun q => q.val w) := by
  letI := projectiveWordTopology d
  have hc : Continuous (fun q : State => fun R : ℕ => weightedWords R q) :=
    continuous_induced_dom
  have hW : Continuous (fun q : State => weightedWords 0 q) :=
    (continuous_apply (0:ℕ)).comp hc
  have hv : Continuous (fun f : L => f w) := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    change ‖(x-y) w‖≤‖x-y‖
    exact lp.norm_apply_le_norm (by simp) _ _
  simpa [weightedWords] using hv.comp hW

theorem projective_word_borel :
    @borel State (projectiveWordTopology d) = (inferInstance : MeasurableSpace State) := by
  let ambient : TopologicalSpace State := inferInstance
  letI : TopologicalSpace State := projectiveWordTopology d
  apply le_antisymm
  · letI : MeasurableSpace (ℕ → L) := borel _
    letI : BorelSpace (ℕ → L) := ⟨rfl⟩
    have H : Measurable (fun q : State => fun R : ℕ => weightedWords R q) := by
      apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset W))
        (f := fun s (q : State) (R : ℕ) => ∑ w ∈ s, lp.single 1 w (weightedWords R q w))
      · intro s
        letI : TopologicalSpace State := ambient
        have hc : @Continuous State (ℕ→L) ambient _
            (fun q R => ∑ w ∈ s, lp.single 1 w (weightedWords R q w)) := by
          apply continuous_pi
          intro R
          apply continuous_finset_sum
          intro w _
          exact ((lp.singleContinuousLinearMap ℝ (fun _ : W => ℝ) 1 w).continuous).comp
            (((continuous_apply w).comp continuous_subtype_val).mul continuous_const)
        letI : TopologicalSpace State := ambient
        exact hc.measurable
      · exact tendsto_pi_nhds.2 fun q => tendsto_pi_nhds.2 fun r =>
          lp.hasSum_single (by simp) (weightedWords r q)
    apply MeasurableSpace.generateFrom_le
    intro U hU
    obtain ⟨V,hV,rfl⟩ := hU
    exact H hV.measurableSet
  · change MeasurableSpace.comap (Subtype.val : State→W→ℝ) inferInstance ≤ _
    have H : @Measurable State (W→ℝ) (@borel State (projectiveWordTopology d)) _
        (Subtype.val : State→W→ℝ) := by
      letI : MeasurableSpace State := borel State
      letI : BorelSpace State := ⟨rfl⟩
      exact measurable_pi_lambda _ (fun w => (continuous_word_in_projective w).measurable)
    exact H.comap_le

#print axioms projective_word_borel
end LyonsTransport
