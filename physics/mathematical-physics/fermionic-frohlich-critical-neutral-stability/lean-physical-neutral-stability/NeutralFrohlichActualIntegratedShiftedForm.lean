import NeutralFrohlichActualShortFieldCosts
import NeutralFrohlichPhysicalSpinStability

/-! Eq. (4.4) for the actual configuration-dependent disjoint balls, with
the weak-form commutator/scalar cancellation and profile scaling as
separate physical inputs. The local operator estimates are derived and
integrated, not postulated as a shifted-form lower bound. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace NeutralFrohlichGram
open NeutralFrohlichSplit

variable {Y E ι : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def frameBall (x : ι → Y) (c0 α : ℝ) (i : ι) : Set Y :=
  Metric.ball (x i) (localRadius c0 α (nearestSeparation x i))

def frameRadiusCost (x : ι → Y) (c0 α : ℝ) : ℝ :=
  ∑ i, (localRadius c0 α (nearestSeparation x i))⁻¹

structure ActualShortFieldFrame (ν : Measure Y) (x : ι → Y) (c0 α Ch Cr : ℝ) where
  ψ : E
  g : Y → E
  p : ι → Fin 3 → E
  h : ι → Fin 3 → Y → ℝ
  r : ι → Y → ℝ
  bd : ι → Fin 3 → E
  hzero : ∀ i l y, y ∉ frameBall x c0 α i → h i l y = 0
  rzero : ∀ i y, y ∉ frameBall x c0 α i → r i y = 0
  hh : ∀ i l, MemLp (h i l) 2 ν
  hr : ∀ i, MemLp (r i) 2 ν
  hg : MemLp g 2 ν
  trace : ∀ i, (∑ l, ∫ y, ‖h i l y‖^2 ∂ν) ≤ Ch*globalRadius c0 α
  residualTrace : (∑ i, ∫ y, ‖r i y‖^2 ∂ν) ≤ Cr*frameRadiusCost x c0 α
  CCR : ∀ i l, ‖bd i l‖^2 = ‖actualSmear ν (h i l) g‖^2 +
     (∫ y, ‖h i l y‖^2 ∂ν)*‖ψ‖^2

theorem frame_radius_cost_nonneg (x : ι → Y) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0 : 0 < c0) (hα : 0 < α) :
    0 ≤ frameRadiusCost x c0 α := by
  unfold frameRadiusCost
  apply Finset.sum_nonneg
  intro i hi
  apply inv_nonneg.mpr
  unfold localRadius
  exact le_min (globalRadius_pos hc0 hα).le
    (div_nonneg (nearestSeparation_pos x hx i).le (by norm_num))

theorem actual_short_frame_cost_bounds (ν : Measure Y) (x : ι → Y) (hx : Function.Injective x)
    (c0 α Ch Cr : ℝ) (hc0 : 0 < c0) (hα : 0 < α) (hCh : 0 ≤ Ch) (hCr : 0 ≤ Cr)
    (F : ActualShortFieldFrame (E := E) ν x c0 α Ch Cr) :
    commutatorCost ν (√α) F.p F.h F.g F.bd ≤ localKinetic F.p/4+
      16*α*Ch*globalRadius c0 α*shiftedNumber ν F.g+
      8*α*Ch*globalRadius c0 α*(Fintype.card ι:ℝ)*‖F.ψ‖^2 ∧
    residualCost ν (√α) F.ψ F.r F.g ≤ shiftedNumber ν F.g/4+
      4*α*Cr*frameRadiusCost x c0 α*‖F.ψ‖^2 := by
  have hd : Pairwise (fun i j => Disjoint (frameBall x c0 α i) (frameBall x c0 α j)) :=
    actual_moving_balls_pairwise_disjoint x c0 α
  have hs : ∀ i, MeasurableSet (frameBall x c0 α i) := fun i => Metric.isOpen_ball.measurableSet
  have h1 := actual_commutator_cost_bound ν (frameBall x c0 α) hs hd F.h F.g F.bd F.ψ F.p
    (√α) (Ch*globalRadius c0 α) F.hzero F.hh F.hg
    (mul_nonneg hCh (globalRadius_pos hc0 hα).le) F.trace F.CCR
  have h2 := actual_residual_cost_bound ν (frameBall x c0 α) hd F.r F.rzero F.hr F.g F.hg F.ψ
    (√α) (Cr*frameRadiusCost x c0 α) (Real.sqrt_nonneg _)
    (mul_nonneg hCr (frame_radius_cost_nonneg x hx c0 α hc0 hα)) F.residualTrace
  rw [Real.sq_sqrt hα.le] at h1 h2
  constructor
  · linarith only [h1]
  · linarith only [h2]

section Outer
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Physical configuration integration with actual local frame data.
The scalar and commutator inputs express the weak-form identity
(4.1)–(4.3); the estimates on their absolute values at the level of the
actual norm-product integrands are the elementary form-pairing inputs.
Once supplied, neither the N-uniform Gram estimate nor (4.4) is assumed. -/
theorem neutral_shifted_bound_from_actual_short_frames
    (ν : Measure Y) (μ : Measure Ω) (x : Ω → ι → Y)
    (c0 α Ch Cr Cs C : ℝ) (hc0 : 0 < c0) (hα : 0 < α)
    (hCh : 0 ≤ Ch) (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs)
    (hC1 : 16*Ch ≤ C) (hC2 : 4*Cr+Cs ≤ C) (hcap0 : C*c0 ≤ 1/4)
    (F : ∀ X, ActualShortFieldFrame (E := E) ν (x X) c0 α Ch Cr)
    (hColl : ∀ᵐ X ∂μ, Function.Injective (x X))
    (hMass : Integrable (fun X => ‖(F X).ψ‖^2) μ)
    (hNorm : (∫ X, ‖(F X).ψ‖^2 ∂μ) = 1)
    (hT : Integrable (fun X => localKinetic (F X).p) μ)
    (hG : Integrable (fun X => shiftedNumber ν (F X).g) μ)
    (hR : Integrable (fun X => frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2) μ)
    (hIc : Integrable (fun X => commutatorCost ν (√α) (F X).p (F X).h (F X).g (F X).bd) μ)
    (hIr : Integrable (fun X => residualCost ν (√α) (F X).ψ (F X).r (F X).g) μ)
    (H Comm Res scalar : ℝ)
    (hComm : |Comm| ≤ ∫ X, commutatorCost ν (√α) (F X).p (F X).h (F X).g (F X).bd ∂μ)
    (hRes : |Res| ≤ ∫ X, residualCost ν (√α) (F X).ψ (F X).r (F X).g ∂μ)
    (hScalar : |scalar| ≤ Cs*α*(∫ X, frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2 ∂μ))
    (hExact : H = (∫ X, localKinetic (F X).p ∂μ)+
      (∫ X, shiftedNumber ν (F X).g ∂μ)-Comm+Res+scalar) :
    (3/4:ℝ)*(∫ X, localKinetic (F X).p ∂μ)+
      (1/2:ℝ)*(∫ X, shiftedNumber ν (F X).g ∂μ)-
      C*α*(∫ X, frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2 ∂μ)-
      C*α*globalRadius c0 α*(Fintype.card ι:ℝ) ≤ H := by
  let R := globalRadius c0 α
  let N : ℝ := Fintype.card ι
  have hRnonneg : 0 ≤ R := (globalRadius_pos hc0 hα).le
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC : 0 ≤ C := by linarith
  have hcap : C*α*R ≤ 1/4 := by
    have hR' : R ≤ c0/α := min_le_right _ _
    have h := (le_div_iff₀ hα).mp hR'
    have hh := mul_le_mul_of_nonneg_left h hC
    linarith only [hh,hcap0]
  have hpt : ∀ᵐ X ∂μ,
      commutatorCost ν (√α) (F X).p (F X).h (F X).g (F X).bd ≤
        localKinetic (F X).p/4+16*α*Ch*R*shiftedNumber ν (F X).g+
          (8*α*Ch*R*N)*‖(F X).ψ‖^2 ∧
      residualCost ν (√α) (F X).ψ (F X).r (F X).g ≤
        shiftedNumber ν (F X).g/4+(4*α*Cr)*(frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2) := by
    filter_upwards [hColl] with X hX
    obtain ⟨hc,hr⟩ := actual_short_frame_cost_bounds ν (x X) hX c0 α Ch Cr hc0 hα hCh hCr (F X)
    constructor
    · exact hc
    · linarith only [hr]
  have hcInt := integral_mono_ae hIc
    (((hT.div_const 4).add (hG.const_mul (16*α*Ch*R))).add (hMass.const_mul (8*α*Ch*R*N)))
    (hpt.mono fun X hX => hX.1)
  have hrInt := integral_mono_ae hIr ((hG.div_const 4).add (hR.const_mul (4*α*Cr)))
    (hpt.mono fun X hX => hX.2)
  change _ ≤ ∫ X, (localKinetic (F X).p/4+16*α*Ch*R*shiftedNumber ν (F X).g)+
      (8*α*Ch*R*N)*‖(F X).ψ‖^2 ∂μ at hcInt
  change _ ≤ ∫ X, shiftedNumber ν (F X).g/4+(4*α*Cr)*(frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2) ∂μ at hrInt
  rw [integral_add (f := fun X => localKinetic (F X).p/4+16*α*Ch*R*shiftedNumber ν (F X).g)
      (g := fun X => (8*α*Ch*R*N)*‖(F X).ψ‖^2)
      ((hT.div_const 4).add (hG.const_mul (16*α*Ch*R))) (hMass.const_mul (8*α*Ch*R*N)),
    integral_add (f := fun X => localKinetic (F X).p/4)
      (g := fun X => 16*α*Ch*R*shiftedNumber ν (F X).g)
      (hT.div_const 4) (hG.const_mul (16*α*Ch*R)),
    integral_div, integral_const_mul, integral_const_mul, hNorm, mul_one] at hcInt
  rw [integral_add (f := fun X => shiftedNumber ν (F X).g/4)
      (g := fun X => (4*α*Cr)*(frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2))
      (hG.div_const 4) (hR.const_mul (4*α*Cr)),
    integral_div, integral_const_mul] at hrInt
  have hGnonneg : 0 ≤ ∫ X, shiftedNumber ν (F X).g ∂μ :=
    integral_nonneg fun X => integral_nonneg fun y => sq_nonneg _
  have hRcostnonneg : 0 ≤ ∫ X, frameRadiusCost (x X) c0 α*‖(F X).ψ‖^2 ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hColl] with X hX
    exact mul_nonneg (frame_radius_cost_nonneg (x X) hX c0 α hc0 hα) (sq_nonneg _)
  exact neutral_shifted_bound_assembly α R _ _ N _ H Comm Res scalar Ch Cr Cs C
    hα.le hRnonneg hN hGnonneg hRcostnonneg hCh hCr hCs hC1 hC2 hcap
    (hComm.trans hcInt) (hRes.trans hrInt) hScalar hExact

end Outer
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.frame_radius_cost_nonneg
#print axioms NeutralFrohlichGram.actual_short_frame_cost_bounds
#print axioms NeutralFrohlichGram.neutral_shifted_bound_from_actual_short_frames

