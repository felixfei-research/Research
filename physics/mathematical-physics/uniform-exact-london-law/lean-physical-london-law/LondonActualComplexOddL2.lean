import LondonActualOddSectorOperator
import LondonComplexLpBridge

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open LondonOperator RealComplexification
open scoped BigOperators ENNReal Topology InnerProductSpace LinearPMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]

/-- Pointwise parity is equivalent to the exact L² flip equality for
either real or complex wavefunctions. -/
lemma london_pair_flip_odd_ae {F:Type*}[NormedAddCommGroup F]
    (f:Lp F 2 (μ.prod μ))(side:Bool):
    (Lp.compMeasurePreserving (londonPairFlip side) (london_pair_flip_preserving μ side)) f = -f ↔
      ∀ᵐp ∂μ.prod μ,f (londonPairFlip side p)= -f p := by
  have hA:=Lp.coeFn_compMeasurePreserving f (london_pair_flip_preserving μ side)
  have hN:=Lp.coeFn_neg f
  constructor
  · intro h
    rw [h] at hA
    filter_upwards [hA,hN] with p hp hn
    change (-f) p = f (londonPairFlip side p) at hp
    change (-f) p = -f p at hn
    exact hp.symm.trans hn
  · intro h
    apply Lp.ext
    filter_upwards [hA,hN,h] with p hp hn hP
    change _ = f (londonPairFlip side p) at hp
    change (-f) p = -f p at hn
    exact hp.trans (hP.trans hn.symm)

/-- The physical complex odd/odd L² sector of the usual complex
Schrödinger Hilbert space. -/
def londonComplexL2Flip (side:Bool):Lp ℂ 2 (μ.prod μ)→ₗᵢ[ℂ] Lp ℂ 2 (μ.prod μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (londonPairFlip side) (london_pair_flip_preserving μ side)

def londonComplexL2IsOddPair (f:Lp ℂ 2 (μ.prod μ)):Prop :=
  ∀side:Bool,londonComplexL2Flip μ side f= -f

def londonComplexOddL2Sector : Submodule ℂ (Lp ℂ 2 (μ.prod μ)) where
  carrier := {f | londonComplexL2IsOddPair μ f}
  zero_mem' := by intro side;simp
  add_mem' := by
    intro x y hx hy side
    change londonComplexL2IsOddPair μ x at hx
    change londonComplexL2IsOddPair μ y at hy
    rw [map_add,hx side,hy side,neg_add]
  smul_mem' := by
    intro a x hx side
    change londonComplexL2IsOddPair μ x at hx
    rw [map_smul,hx side,smul_neg]

lemma londonComplexOddL2Sector_closed : IsClosed (londonComplexOddL2Sector μ : Set (Lp ℂ 2 (μ.prod μ))) := by
  change IsClosed {f:Lp ℂ 2 (μ.prod μ) | ∀side:Bool,londonComplexL2Flip μ side f = -f}
  rw [show {f:Lp ℂ 2 (μ.prod μ) | ∀side:Bool,londonComplexL2Flip μ side f = -f} =
    ⋂side:Bool,{f:Lp ℂ 2 (μ.prod μ) | londonComplexL2Flip μ side f = -f} by ext f;simp]
  exact isClosed_iInter (fun side=>isClosed_eq (londonComplexL2Flip μ side).continuous continuous_id.neg)

instance londonComplexOddL2Sector_complete : CompleteSpace (londonComplexOddL2Sector μ) := by
  letI : IsClosed (londonComplexOddL2Sector μ : Set (Lp ℂ 2 (μ.prod μ))) := londonComplexOddL2Sector_closed μ
  exact IsClosed.completeSpace_coe

/-- Real and imaginary parts of a physical complex odd wave are
themselves physical real odd waves. -/
theorem london_complex_odd_parts (f:londonComplexOddL2Sector μ) :
    londonL2IsOddPair μ (Complex.reCLM.compLpL 2 (μ.prod μ) (f:Lp ℂ 2 (μ.prod μ))) ∧
    londonL2IsOddPair μ (Complex.imCLM.compLpL 2 (μ.prod μ) (f:Lp ℂ 2 (μ.prod μ))) := by
  let F:=(f:Lp ℂ 2 (μ.prod μ))
  have hF:londonComplexL2IsOddPair μ F:=f.property
  constructor
  · intro side
    change (Lp.compMeasurePreserving (londonPairFlip side) (london_pair_flip_preserving μ side))
      (Complex.reCLM.compLpL 2 (μ.prod μ) F)=-Complex.reCLM.compLpL 2 (μ.prod μ) F
    apply (london_pair_flip_odd_ae μ _ side).2
    have hOdd:∀ᵐp ∂μ.prod μ,F (londonPairFlip side p) = -F p :=
      (london_pair_flip_odd_ae μ F side).1 (hF side)
    have hR:=Complex.reCLM.coeFn_compLpL F
    filter_upwards [hR,(london_pair_flip_preserving μ side).quasiMeasurePreserving.ae hR,hOdd] with p hp hFlip hO
    change (Complex.reCLM.compLpL 2 (μ.prod μ) F (londonPairFlip side p))=
      -(Complex.reCLM.compLpL 2 (μ.prod μ) F p)
    rw [hFlip,hp,hO,map_neg]
  · intro side
    change (Lp.compMeasurePreserving (londonPairFlip side) (london_pair_flip_preserving μ side))
      (Complex.imCLM.compLpL 2 (μ.prod μ) F)=-Complex.imCLM.compLpL 2 (μ.prod μ) F
    apply (london_pair_flip_odd_ae μ _ side).2
    have hOdd:∀ᵐp ∂μ.prod μ,F (londonPairFlip side p) = -F p :=
      (london_pair_flip_odd_ae μ F side).1 (hF side)
    have hR:=Complex.imCLM.coeFn_compLpL F
    filter_upwards [hR,(london_pair_flip_preserving μ side).quasiMeasurePreserving.ae hR,hOdd] with p hp hFlip hO
    change (Complex.imCLM.compLpL 2 (μ.prod μ) F (londonPairFlip side p))=
      -(Complex.imCLM.compLpL 2 (μ.prod μ) F p)
    rw [hFlip,hp,hO,map_neg]

def londonComplexOddReadLinear : RealComplexification (londonOddL2Sector μ) →ₗ[ℂ] Lp ℂ 2 (μ.prod μ) :=
  (lpComplexificationLinear (μ.prod μ)).comp
    (RealComplexification.lift (londonOddL2Sector μ).subtypeL).toLinearMap

lemma londonComplexOddRead_ae (x:RealComplexification (londonOddL2Sector μ)) :
    ∀ᵐp ∂μ.prod μ,londonComplexOddReadLinear μ x p =
      ((re (V:=londonOddL2Sector μ) x).val p:ℂ)+((im (V:=londonOddL2Sector μ) x).val p:ℂ)*Complex.I := by
  have H:=lpComplexificationRead_ae (μ.prod μ) (RealComplexification.lift (londonOddL2Sector μ).subtypeL x)
  filter_upwards [H] with p hp
  change lpComplexificationRead (μ.prod μ) (RealComplexification.lift (londonOddL2Sector μ).subtypeL x) p = _
  rw [hp,RealComplexification.lift_re,RealComplexification.lift_im]
  rfl

theorem londonComplexOddRead_odd (x:RealComplexification (londonOddL2Sector μ)) :
    londonComplexL2IsOddPair μ (londonComplexOddReadLinear μ x) := by
  intro side
  apply (london_pair_flip_odd_ae μ _ side).2
  let f:Lp ℝ 2 (μ.prod μ):=(re (V:=londonOddL2Sector μ) x).val
  let g:Lp ℝ 2 (μ.prod μ):=(im (V:=londonOddL2Sector μ) x).val
  have hF:londonL2IsOddPair μ f:=(re (V:=londonOddL2Sector μ) x).property
  have hG:londonL2IsOddPair μ g:=(im (V:=londonOddL2Sector μ) x).property
  have h1:∀ᵐp ∂μ.prod μ,f (londonPairFlip side p)= -f p:=
    (london_pair_flip_odd_ae μ f side).1 (hF side)
  have h2:∀ᵐp ∂μ.prod μ,g (londonPairFlip side p)= -g p:=
    (london_pair_flip_odd_ae μ g side).1 (hG side)
  have hR:=londonComplexOddRead_ae μ x
  filter_upwards [h1,h2,hR,(london_pair_flip_preserving μ side).quasiMeasurePreserving.ae hR] with p hp hq hR hFlip
  rw [hFlip,hR]
  change (f (londonPairFlip side p):ℂ)+(g (londonPairFlip side p):ℂ)*Complex.I =
    -((f p:ℂ)+(g p:ℂ)*Complex.I)
  rw [hp,hq];push_cast;ring

def londonComplexOddReadRestricted : RealComplexification (londonOddL2Sector μ) →ₗ[ℂ] londonComplexOddL2Sector μ :=
  (londonComplexOddReadLinear μ).codRestrict (londonComplexOddL2Sector μ) (londonComplexOddRead_odd μ)

lemma londonComplexOddRead_norm (x:RealComplexification (londonOddL2Sector μ)) :
    ‖londonComplexOddReadRestricted μ x‖=‖x‖ := by
  rw [Submodule.coe_norm]
  change ‖lpComplexificationRead (μ.prod μ) (RealComplexification.lift (londonOddL2Sector μ).subtypeL x)‖=_
  rw [lpComplexification_norm]
  have H:‖RealComplexification.lift (londonOddL2Sector μ).subtypeL x‖^2=‖x‖^2 := by
    rw [RealComplexification.norm_sq,RealComplexification.norm_sq,RealComplexification.lift_re,RealComplexification.lift_im]
    rfl
  nlinarith only [H,norm_nonneg (RealComplexification.lift (londonOddL2Sector μ).subtypeL x),norm_nonneg x]

def londonComplexOddIsometry : RealComplexification (londonOddL2Sector μ) →ₗᵢ[ℂ] londonComplexOddL2Sector μ :=
  ⟨londonComplexOddReadRestricted μ,londonComplexOddRead_norm μ⟩

theorem londonComplexOddIsometry_surjective : Function.Surjective (londonComplexOddIsometry μ) := by
  intro f
  let F:=(f:Lp ℂ 2 (μ.prod μ))
  let x:RealComplexification (londonOddL2Sector μ):=
    mk ⟨Complex.reCLM.compLpL 2 (μ.prod μ) F,(london_complex_odd_parts μ f).1⟩
      ⟨Complex.imCLM.compLpL 2 (μ.prod μ) F,(london_complex_odd_parts μ f).2⟩
  refine ⟨x,Subtype.ext ?_⟩
  apply Lp.ext
  change londonComplexOddReadLinear μ x=ᵐ[μ.prod μ] F
  filter_upwards [londonComplexOddRead_ae μ x,Complex.reCLM.coeFn_compLpL F,
    Complex.imCLM.coeFn_compLpL F] with p hp hr hi
  rw [hp]
  change (Complex.reCLM.compLpL 2 (μ.prod μ) F p:ℂ)+(Complex.imCLM.compLpL 2 (μ.prod μ) F p:ℂ)*Complex.I=F p
  rw [hr,hi]
  exact Complex.re_add_im (F p)

/-- The actual complex odd physical Hilbert space, not an abstract
surrogate, is unitarily identical to the complexification of its
real odd space. -/
def londonComplexOddUnitary : RealComplexification (londonOddL2Sector μ) ≃ₗᵢ[ℂ] londonComplexOddL2Sector μ :=
  LinearIsometryEquiv.ofSurjective (londonComplexOddIsometry μ) (londonComplexOddIsometry_surjective μ)

#print axioms london_pair_flip_odd_ae
#print axioms london_complex_odd_parts
#print axioms londonComplexOddRead_odd
#print axioms londonComplexOddRead_norm
#print axioms londonComplexOddIsometry_surjective
end
end LondonLower
