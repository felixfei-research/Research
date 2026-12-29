import ASEPFiniteRangeFiniteBalancedEnergySector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

abbrev ASEPFiniteRangeCycleState (ι:Type*):=ι→Fin 3

def asepFiniteRangeCycleSwap {ι:Type*} [DecidableEq ι] (e:ι≃ι) (i:ι) (a:ASEPFiniteRangeCycleState ι):ASEPFiniteRangeCycleState ι:=
  a ∘ Equiv.swap i (e i)

def asepFiniteRangeCycleActive {ι:Type*} (e:ι≃ι) (i:ι) (a:ASEPFiniteRangeCycleState ι):Prop:=
  a i≠0∧a (e i)=0

def asepFiniteRangeCycleReverseActive {ι:Type*} (e:ι≃ι) (i:ι) (a:ASEPFiniteRangeCycleState ι):Prop:=
  a i=0∧a (e i)≠0

theorem asepFiniteRangeCycleSwapInvolutive {ι:Type*} [DecidableEq ι] (e:ι≃ι) (i:ι):
    Function.Involutive (asepFiniteRangeCycleSwap e i):=by
  intro a
  funext j
  simp [asepFiniteRangeCycleSwap,Function.comp_def,Equiv.swap_apply_self,Equiv.swap_apply_right,Equiv.swap_apply_left]

theorem asepFiniteRangeCycleActiveSwap {ι:Type*} [DecidableEq ι] (e:ι≃ι) (i:ι) (a:ASEPFiniteRangeCycleState ι):
    asepFiniteRangeCycleActive e i (asepFiniteRangeCycleSwap e i a)↔asepFiniteRangeCycleReverseActive e i a:=by
  simp [asepFiniteRangeCycleActive,asepFiniteRangeCycleReverseActive,asepFiniteRangeCycleSwap,Function.comp_def,and_comm]

theorem asepFiniteRangeCycleActiveBalance {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι) (a:ASEPFiniteRangeCycleState ι):
    (∑i,if asepFiniteRangeCycleActive e i a then (1:ℝ) else 0)=
      ∑i,if asepFiniteRangeCycleReverseActive e i a then (1:ℝ) else 0:=by
  have H(i:ι):(if asepFiniteRangeCycleActive e i a then (1:ℝ) else 0)-
      (if asepFiniteRangeCycleReverseActive e i a then 1 else 0)=
      (if a i≠0 then 1 else 0)-(if a (e i)≠0 then 1 else 0):=by
    by_cases h:a i=0 <;> by_cases k:a (e i)=0 <;>
      simp [asepFiniteRangeCycleActive,asepFiniteRangeCycleReverseActive,h,k]
  have hs:∑i,(if a i≠0 then (1:ℝ) else 0)=∑i,(if a (e i)≠0 then 1 else 0):=
    (Equiv.sum_comp e (fun i=>if a i≠0 then (1:ℝ) else 0)).symm
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  simp_rw [H]
  rw [Finset.sum_sub_distrib,hs,sub_self]

def asepFiniteRangeCycleKernel {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι)
    (a b:ASEPFiniteRangeCycleState ι):ℝ:=
  ∑i,if asepFiniteRangeCycleActive e i a∧asepFiniteRangeCycleSwap e i a=b then 1 else 0

theorem asepFiniteRangeCycleKernelNonneg {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι)
    (a b:ASEPFiniteRangeCycleState ι):0≤asepFiniteRangeCycleKernel e a b:=by
  unfold asepFiniteRangeCycleKernel
  exact Finset.sum_nonneg fun i _=>by split_ifs <;> norm_num

theorem asepFiniteRangeCycleKernelBalance {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι)
    (a:ASEPFiniteRangeCycleState ι):
    (∑b,asepFiniteRangeCycleKernel e a b)=∑b,asepFiniteRangeCycleKernel e b a:=by
  unfold asepFiniteRangeCycleKernel
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun i j=>if asepFiniteRangeCycleActive e j i∧asepFiniteRangeCycleSwap e j i=a then (1:ℝ) else 0)]
  have H(i:ι): (∑b:ASEPFiniteRangeCycleState ι,if asepFiniteRangeCycleActive e i a∧asepFiniteRangeCycleSwap e i a=b then (1:ℝ) else 0)=
      if asepFiniteRangeCycleActive e i a then 1 else 0:=by
    by_cases h:asepFiniteRangeCycleActive e i a
    · simp [h,Finset.sum_ite_eq']
    · simp [h]
  have J(i:ι): (∑b:ASEPFiniteRangeCycleState ι,if asepFiniteRangeCycleActive e i b∧asepFiniteRangeCycleSwap e i b=a then (1:ℝ) else 0)=
      if asepFiniteRangeCycleReverseActive e i a then 1 else 0:=by
    have he(b:ASEPFiniteRangeCycleState ι):asepFiniteRangeCycleSwap e i b=a↔b=asepFiniteRangeCycleSwap e i a:=by
      constructor
      · intro h;rw [←h,asepFiniteRangeCycleSwapInvolutive e i b]
      · intro h;rw [h,asepFiniteRangeCycleSwapInvolutive e i a]
    simp_rw [he]
    rw [Finset.sum_congr rfl (fun b _=>show (if asepFiniteRangeCycleActive e i b∧b=asepFiniteRangeCycleSwap e i a then (1:ℝ) else 0)=
      (if b=asepFiniteRangeCycleSwap e i a then (if asepFiniteRangeCycleActive e i (asepFiniteRangeCycleSwap e i a) then 1 else 0) else 0) by
        by_cases hb:b=asepFiniteRangeCycleSwap e i a <;> simp [hb])]
    simp [asepFiniteRangeCycleActiveSwap]
  simp_rw [H,J]
  exact asepFiniteRangeCycleActiveBalance e a

theorem asepFiniteRangeTaggedCycleEnergySector {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι):
    let q:=asepFiniteRangeCycleKernel e
    ∃C:ℝ,0≤C∧∀f g,|∑i,∑j,q i j*f i*(g j-g i)|≤
      C*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy q f)*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy q g):=
  asepFiniteRangeFiniteBalancedEnergySector _ (asepFiniteRangeCycleKernelNonneg e) (asepFiniteRangeCycleKernelBalance e)

#print axioms asepFiniteRangeCycleActiveBalance
#print axioms asepFiniteRangeCycleKernelBalance
#print axioms asepFiniteRangeTaggedCycleEnergySector
end
end ASEPTwoPin
