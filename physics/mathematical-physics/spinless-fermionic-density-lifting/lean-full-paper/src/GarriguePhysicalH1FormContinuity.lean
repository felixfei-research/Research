import GarriguePhysicalH1PairBound
import LiebActualH1LinearCore

noncomputable section
open scoped ENNReal NNReal Topology BigOperators ContDiff
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Z" => ActualH1Ambient N d H
local notation "D" => (((d+1:ℕ):ℝ≥0∞)^2)

theorem physical_pairRoot_memLp {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=H) volume w C) (i j:Fin (N+1)) (hij:i≠j)
    {z:Z} (hz:z∈actualH1ZeroSet Ω) :
    MemLp (fun x=>potentialWeightRoot (physicalPairWeight w i j) x • z.1 x) 2 volume := by
  apply weightedRoot_memLp _ (physical_pairWeight_measurable hw i j).aemeasurable
    (physical_pairWeight_finite hw hf i j hij) _ (Lp.memLp z.1).aestronglyMeasurable
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (graphSquaredBound_finite (by simp) z))
    (physical_pairForm_H1 hw hf hC h i j hij hz)

theorem physical_pairForm_H1_continuous {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=H) volume w C) (i j:Fin (N+1)) (hij:i≠j) :
    Continuous (fun z:actualH1ZeroSubmodule (H:=H) Ω=>
      weightedSquareLIntegral (μ:=volume) (physicalPairWeight w i j) z.val.1) := by
  let W := physicalPairWeight w i j
  have hWF := physical_pairWeight_finite hw hf i j hij
  let L (z:actualH1ZeroSubmodule (H:=H) Ω) : Lp H 2 volume :=
    (physical_pairRoot_memLp hw hf hC h i j hij z.property).toLp (fun x=>potentialWeightRoot W x • z.val.1 x)
  have hL (z:actualH1ZeroSubmodule (H:=H) Ω) :
      ‖L z‖ₑ^(2:ℝ)=weightedSquareLIntegral (μ:=volume) W z.val.1 :=
    weightedRootLp_norm W hWF _ _
  suffices hc:Continuous L by
    exact (ENNReal.continuous_rpow_const.comp hc.enorm).congr (fun z=>hL z)
  rw [continuous_iff_continuousAt]
  intro z
  have hC0 : Tendsto (fun q:actualH1ZeroSubmodule (H:=H) Ω=>C*graphSquaredBound D (q.val-z.val))
      (𝓝 z) (𝓝 0) := by
    have hd : Continuous (fun q:actualH1ZeroSubmodule (H:=H) Ω=>C*graphSquaredBound D (q.val-z.val)) :=
      (ENNReal.continuous_const_mul hC).comp ((graphSquaredBound_continuous (by simp)).comp
        (continuous_subtype_val.sub continuous_const))
    convert hd.continuousAt.tendsto using 1
    simp [graphSquaredBound]
  have hB (q:actualH1ZeroSubmodule (H:=H) Ω) :
      ‖L q-L z‖ₑ^(2:ℝ)≤C*graphSquaredBound D (q.val-z.val) := by
    rw [weightedRootLp_difference W _ _ _ _ hWF]
    have he : (fun x=>q.val.1 x-z.val.1 x)=ᵐ[volume] ⇑(q.val.1-z.val.1) := (Lp.coeFn_sub _ _).symm
    rw [weightedSquare_ae_congr W he]
    exact physical_pairForm_H1 hw hf hC h i j hij (show q.val-z.val∈actualH1ZeroSet Ω from
      (actualH1ZeroSubmodule Ω).sub_mem q.property z.property)
  have h0 : Tendsto (fun q:actualH1ZeroSubmodule (H:=H) Ω=>‖L q-L z‖ₑ^(2:ℝ)) (𝓝 z) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC0 (fun _=>zero_le _) hB
  have hr := ENNReal.continuous_rpow_const (y:=(1/2:ℝ)) |>.continuousAt.tendsto.comp h0
  have hh : Tendsto (fun q:actualH1ZeroSubmodule (H:=H) Ω=>‖L q-L z‖ₑ) (𝓝 z) (𝓝 0) := by
    simpa only [Function.comp_def,←ENNReal.rpow_mul,show (2:ℝ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one,
      ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] using hr
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr (by simpa only [Function.comp_def,toReal_enorm,ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞)≠⊤)).tendsto.comp hh)

#print axioms physical_pairRoot_memLp
#print axioms physical_pairForm_H1_continuous
end GarrigueFull
