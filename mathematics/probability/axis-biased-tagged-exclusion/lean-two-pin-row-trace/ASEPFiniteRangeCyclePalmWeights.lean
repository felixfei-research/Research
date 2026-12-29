import ASEPFiniteRangeAbsoluteTagLabels
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCycleLabelWeight (ρ:ℝ) (a:Fin 3):ℝ:=
  if a=0 then 1-ρ else if a=1 then ρ else 1

def asepFiniteRangeCyclePalmWeight {ι:Type*} [Fintype ι] (ρ:ℝ) (tags:ℕ) (a:ASEPFiniteRangeCycleState ι):ℝ:=
  if (Finset.univ.filter (fun i=>a i=2)).card=tags then ∏i,asepFiniteRangeCycleLabelWeight ρ (a i) else 0

theorem asepFiniteRangeCyclePalmWeightNonneg {ι:Type*} [Fintype ι] (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (tags:ℕ) (a:ASEPFiniteRangeCycleState ι):0≤asepFiniteRangeCyclePalmWeight ρ tags a:=by
  unfold asepFiniteRangeCyclePalmWeight
  split_ifs
  · apply Finset.prod_nonneg
    intro i _
    unfold asepFiniteRangeCycleLabelWeight
    split_ifs <;> linarith
  · exact le_rfl

theorem asepFiniteRangeCycleTagCardSwap {ι:Type*} [Fintype ι] [DecidableEq ι]
    (e:ι≃ι) (i:ι) (a:ASEPFiniteRangeCycleState ι):
    (Finset.univ.filter (fun j=>asepFiniteRangeCycleSwap e i a j=2)).card=(Finset.univ.filter (fun j=>a j=2)).card:=by
  classical
  have H:=asepFiniteRangeCycleSwapLabelMass e i a (fun x=>if x=2 then (1:ℝ) else 0)
  simp only [←Finset.sum_filter,Finset.sum_const, nsmul_eq_mul,mul_one] at H
  exact_mod_cast H

theorem asepFiniteRangeCyclePalmWeightSwap {ι:Type*} [Fintype ι] [DecidableEq ι]
    (e:ι≃ι) (i:ι) (a:ASEPFiniteRangeCycleState ι) (ρ:ℝ) (tags:ℕ):
    asepFiniteRangeCyclePalmWeight ρ tags (asepFiniteRangeCycleSwap e i a)=asepFiniteRangeCyclePalmWeight ρ tags a:=by
  unfold asepFiniteRangeCyclePalmWeight
  rw [asepFiniteRangeCycleTagCardSwap]
  have h:(∏j,asepFiniteRangeCycleLabelWeight ρ (asepFiniteRangeCycleSwap e i a j))=
      ∏j,asepFiniteRangeCycleLabelWeight ρ (a j):=
    Equiv.prod_comp (Equiv.swap i (e i)) (fun j=>asepFiniteRangeCycleLabelWeight ρ (a j))
  rw [h]

theorem asepFiniteRangeCyclePalmComplexSector {ι:Type*} [Fintype ι] [DecidableEq ι]
    (e:ι≃ι):
    ∃C:ℝ,0≤C∧∀ρ (hρ:0≤ρ) (hρ1:ρ≤1) tags (f g:ASEPFiniteRangeCycleState ι→ℂ),
    ‖asepFiniteRangeFiniteComplexPair (fun a b=>asepFiniteRangeCyclePalmWeight ρ tags a*asepFiniteRangeCycleKernel e a b) f g‖≤
      C*Real.sqrt (asepFiniteRangeFiniteComplexEnergy (fun a b=>asepFiniteRangeCyclePalmWeight ρ tags a*asepFiniteRangeCycleKernel e a b) f)*
        Real.sqrt (asepFiniteRangeFiniteComplexEnergy (fun a b=>asepFiniteRangeCyclePalmWeight ρ tags a*asepFiniteRangeCycleKernel e a b) g):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeTaggedCycleComplexUniformWeightedSector e
  exact ⟨C,hC,fun ρ hρ hρ1 tags=>H _ (asepFiniteRangeCyclePalmWeightNonneg ρ hρ hρ1 tags) (fun a i=>asepFiniteRangeCyclePalmWeightSwap e i a ρ tags)⟩

#print axioms asepFiniteRangeCyclePalmWeightNonneg
#print axioms asepFiniteRangeCycleTagCardSwap
#print axioms asepFiniteRangeCyclePalmWeightSwap
#print axioms asepFiniteRangeCyclePalmComplexSector
end
end ASEPTwoPin
