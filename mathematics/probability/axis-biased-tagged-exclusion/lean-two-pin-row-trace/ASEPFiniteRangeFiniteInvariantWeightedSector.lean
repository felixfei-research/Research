import ASEPFiniteRangeTaggedCycleWeightedSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeFiniteInvariantWeightedSector {ι:Type*} [Fintype ι]
    (q:ι→ι→ℝ) (hq:∀i j,0≤q i j) (hbalance:∀i,(∑j,q i j)=(∑j,q j i)):
    ∃C:ℝ,0≤C∧∀(w:ι→ℝ),(∀i,0≤w i)→(∀i j,q i j≠0→w i=w j)→∀f g,
      |∑i,∑j,(w i*q i j)*f i*(g j-g i)|≤
        C*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy (fun i j=>w i*q i j) f)*
          Real.sqrt (asepFiniteRangeFiniteBalancedEnergy (fun i j=>w i*q i j) g):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeFiniteBalancedEnergySector q hq hbalance
  refine ⟨C,hC,?_⟩
  intro w hw hInv f g
  let s:=fun i=>Real.sqrt (w i)
  have hs(i:ι):s i*s i=w i:=by exact Real.mul_self_sqrt (hw i)
  let F:=fun i=>s i*f i
  let G:=fun i=>s i*g i
  have hP(i j:ι):q i j*F i*(G j-G i)=w i*q i j*f i*(g j-g i):=by
    by_cases h0:q i j=0
    · simp [h0]
    have he:s j=s i:=congrArg Real.sqrt (hInv i j h0).symm
    unfold F G
    rw [he]
    calc
      _=s i*s i*q i j*f i*(g j-g i):=by ring
      _=_:=by rw [hs]
  have hE(h:ι→ℝ):asepFiniteRangeFiniteBalancedEnergy q (fun i=>s i*h i)=
      asepFiniteRangeFiniteBalancedEnergy (fun i j=>w i*q i j) h:=by
    unfold asepFiniteRangeFiniteBalancedEnergy
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    by_cases h0:q i j=0
    · simp [h0]
    have he:s j=s i:=congrArg Real.sqrt (hInv i j h0).symm
    change q i j * (s j*h j-s i*h i)^2 = w i*q i j*(h j-h i)^2
    rw [he]
    calc
      _=s i*s i*q i j*(h j-h i)^2:=by ring
      _=_:=by rw [hs]
  have h:=H F G
  simp_rw [hP] at h
  rw [show F=(fun i=>s i*f i) from rfl,show G=(fun i=>s i*g i) from rfl,hE,hE] at h
  exact h

theorem asepFiniteRangeTaggedCycleUniformWeightedSector {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι):
    ∃C:ℝ,0≤C∧∀(w:ASEPFiniteRangeCycleState ι→ℝ),(∀a,0≤w a)→
      (∀a i,w (asepFiniteRangeCycleSwap e i a)=w a)→∀f g,
      |∑a,∑b,(w a*asepFiniteRangeCycleKernel e a b)*f a*(g b-g a)|≤
        C*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy (fun a b=>w a*asepFiniteRangeCycleKernel e a b) f)*
          Real.sqrt (asepFiniteRangeFiniteBalancedEnergy (fun a b=>w a*asepFiniteRangeCycleKernel e a b) g):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeFiniteInvariantWeightedSector _ (asepFiniteRangeCycleKernelNonneg e) (asepFiniteRangeCycleKernelBalance e)
  refine ⟨C,hC,fun w hw hInv=>H w hw ?_⟩
  intro a b hab
  have he:=asepFiniteRangeCycleKernelWeightInvariant e w hInv a b
  exact mul_right_cancel₀ hab he

#print axioms asepFiniteRangeFiniteInvariantWeightedSector
#print axioms asepFiniteRangeTaggedCycleUniformWeightedSector
end
end ASEPTwoPin
