import FA1FFiniteProposalSemigroup
open scoped BigOperators
noncomputable section
namespace FA1FLine
open FA1FFront (End generic_clock_duhamel genericExpCont)
open MeasureTheory Set
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

def badBlockIndicator (G : (V→Bool)→Prop) : FiniteObs (V→Bool) := fun x=>if G x then 0 else 1

private lemma generator_difference_in_bad_set {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (U W : ProposalRule V (V→Bool)) (G : (V→Bool)→Prop)
    (HG : ∀ x, G x → ∀ i b, U i b x=W i b x)
    (f : FiniteObs (V→Bool)) (F : ℝ) (hF : 0≤F) (HF : ‖f‖≤F) (x : V→Bool) :
    |(proposalGeneratorMap q W-proposalGeneratorMap q U) f x| ≤
      (2*(Fintype.card V:ℝ)*F)*badBlockIndicator G x := by
  have eq :
      (proposalGeneratorMap q W-proposalGeneratorMap q U) f x =
        ∑ i,∑ b : Bool,spinWeight q b*(f (W i b x)-f (U i b x)) := by
    simp only [ContinuousLinearMap.sub_apply,Pi.sub_apply,proposal_generator_literal,finiteProposalGenerator,
      ←Finset.sum_sub_distrib,←mul_sub]
    congr 1
    ext i
    congr 1
    ext b
    ring
  rw [eq]
  by_cases hx : G x
  · simp [badBlockIndicator,hx,HG x hx]
  · simp only [badBlockIndicator,hx,if_false,mul_one]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine (Finset.sum_le_sum (g:=fun _=>2*F) ?_).trans_eq ?_
    · intro i _
      apply (Finset.abs_sum_le_sum_abs ..).trans
      have K (b : Bool) : |spinWeight q b*(f (W i b x)-f (U i b x))|≤spinWeight q b*(2*F) := by
        rw [abs_mul,abs_of_nonneg (spinWeight_nonneg hq hQ b)]
        apply mul_le_mul_of_nonneg_left _ (spinWeight_nonneg hq hQ b)
        apply (abs_sub ..).trans
        have H1 := (norm_le_pi_norm f (W i b x)).trans HF
        have H2 := (norm_le_pi_norm f (U i b x)).trans HF
        rw [Real.norm_eq_abs] at H1 H2
        linarith only [H1,H2]
      apply (Finset.sum_le_sum (fun b _=>K b)).trans_eq
      rw [←Finset.sum_mul,Fintype.sum_bool]
      simp [spinWeight]
    · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

/-- Actual comparison of the two finite Poisson heat-bath laws. It uses
only the one-time bad-state probabilities of the original law, not an
independence or stopping-time bound. The test is arbitrary signed bounded. -/
theorem actual_proposal_TV_dominance_by_bad_occupation {q t ε : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (hε : 0≤ε)
    (U W : ProposalRule V (V→Bool)) (G : (V→Bool)→Prop)
    (HG : ∀ x, G x → ∀ i b, U i b x=W i b x)
    (x : V→Bool) (HB : ∀ s∈Icc 0 t, proposalP q s U (badBlockIndicator G) x≤ε)
    (f : FiniteObs (V→Bool)) :
    |proposalP q t W f x-proposalP q t U f x| ≤ 2*(Fintype.card V:ℝ)*‖f‖*t*ε := by
  let A := proposalGeneratorMap q U
  let B := proposalGeneratorMap q W-A
  let Z (s : ℝ) : End (FiniteObs (V→Bool)) := proposalP q s U * B * proposalP q (t-s) W
  let ev : End (FiniteObs (V→Bool)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) x).comp (ContinuousLinearMap.apply ℝ (FiniteObs (V→Bool)) f)
  have hZ : Continuous Z := ((genericExpCont A).mul continuous_const).mul
    ((genericExpCont (proposalGeneratorMap q W)).comp (continuous_const.sub continuous_id))
  have IZ := hZ.intervalIntegrable (μ:=volume) 0 t
  have HAB : A+B=proposalGeneratorMap q W := by dsimp [A,B]; abel
  have E := generic_clock_duhamel A B t
  rw [HAB] at E
  have EE := congrArg ev E
  change proposalP q t W f x = ev (proposalP q t U+∫ s in 0..t,Z s) at EE
  rw [map_add,←ev.intervalIntegral_comp_comm IZ] at EE
  change proposalP q t W f x=proposalP q t U f x+(∫ s in 0..t,ev (Z s)) at EE
  rw [EE,add_sub_cancel_left,←Real.norm_eq_abs]
  let C : ℝ := 2*(Fintype.card V:ℝ)*‖f‖
  have hC : 0≤C := by dsimp [C]; positivity
  have P (s : ℝ) (hs : s∈Icc 0 t) : ‖ev (Z s)‖≤C*ε := by
    let g := proposalP q (t-s) W f
    have hg : ‖g‖≤‖f‖ := proposalP_norm_contraction hq hQ (sub_nonneg.mpr hs.2) W f
    have D (y : V→Bool) : |B g y|≤C*badBlockIndicator G y :=
      generator_difference_in_bad_set hq hQ U W G HG g ‖f‖ (norm_nonneg f) hg y
    have JU := proposalP_mono hq hQ hs.1 U (B g) (C • badBlockIndicator G)
      (fun y=>(le_abs_self _).trans (D y)) x
    have JL := proposalP_mono hq hQ hs.1 U (-(C • badBlockIndicator G)) (B g)
      (fun y=>(abs_le.mp (D y)).1) x
    have T : ev (Z s)=proposalP q s U (B g) x := rfl
    rw [T,Real.norm_eq_abs,abs_le]
    have J := mul_le_mul_of_nonneg_left (HB s hs) hC
    simp only [map_smul,map_neg,Pi.smul_apply,smul_eq_mul,Pi.neg_apply] at JU JL
    exact ⟨(neg_le_neg J).trans JL,JU.trans J⟩
  have L := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun s=>ev (Z s))
    (a:=0) (b:=t) (C:=C*ε) (fun s hs=>P s (by
      rw [uIoc_of_le ht] at hs
      exact ⟨hs.1.le,hs.2⟩))
  rw [sub_zero,abs_of_nonneg ht] at L
  exact L.trans_eq (by dsimp [C]; ring)

#print axioms actual_proposal_TV_dominance_by_bad_occupation
end FA1FLine
