import ASEPActualFreePinPartialFourier
import ASEPActualPinSliceL2
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def freePinPhysicalJoin {m:ℕ} (p:FreeTupleIndex m→ℤ) (a:Site):Fin (m+1)→Site:=
  freeTupleIndexEquiv (m+1) (freePinJoin p (jointIndexEquiv.symm a))

theorem freePinPhysicalJoin_parent {m:ℕ} (p:FreeTupleIndex m→ℤ) (a:Site) (i:Fin m):
    freePinPhysicalJoin p a i.castSucc=freeTupleIndexEquiv m p i:=by
  apply Prod.ext
  · exact freePinJoin_parent p (jointIndexEquiv.symm a) (i,0)
  · exact freePinJoin_parent p (jointIndexEquiv.symm a) (i,1)
theorem freePinPhysicalJoin_new {m:ℕ} (p:FreeTupleIndex m→ℤ) (a:Site):
    freePinPhysicalJoin p a (Fin.last m)=a:=by
  have h:freePinPhysicalJoin p a (Fin.last m)=jointIndexEquiv (jointIndexEquiv.symm a):=by
    apply Prod.ext
    · exact freePinJoin_new p (jointIndexEquiv.symm a) 0
    · exact freePinJoin_new p (jointIndexEquiv.symm a) 1
  exact h.trans (jointIndexEquiv.apply_symm_apply _)

theorem freePinPhysicalJoin_cloud {m:ℕ} (p:FreeTupleIndex m→ℤ) (a:Site):
    tupleCloud (freePinPhysicalJoin p a)=insert a (tupleCloud (freeTupleIndexEquiv m p)):=by
  classical
  ext x
  rw [tupleCloud_mem,Finset.mem_insert,tupleCloud_mem]
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases ?_ ?_ i
    · exact Or.inl (freePinPhysicalJoin_new p a)
    · intro j;exact Or.inr ⟨j,(freePinPhysicalJoin_parent p a j).symm⟩
  · rintro (he|⟨i,he⟩)
    · exact ⟨Fin.last m,(freePinPhysicalJoin_new p a).trans he.symm⟩
    · exact ⟨i.castSucc,(freePinPhysicalJoin_parent p a i).trans he⟩

theorem freePinPhysicalJoin_injective {m:ℕ} (p:FreeTupleIndex m→ℤ) (a:Site):
    Function.Injective (freePinPhysicalJoin p a)↔Function.Injective (freeTupleIndexEquiv m p)∧a∉tupleCloud (freeTupleIndexEquiv m p):=by
  constructor
  · intro h
    constructor
    · intro i j he;apply Fin.castSucc_injective m;apply h
      rw [freePinPhysicalJoin_parent,freePinPhysicalJoin_parent,he]
    · intro ha;obtain ⟨i,hi⟩:=(tupleCloud_mem _ _).1 ha
      have he:freePinPhysicalJoin p a i.castSucc=freePinPhysicalJoin p a (Fin.last m):=by rw [freePinPhysicalJoin_parent,freePinPhysicalJoin_new,hi]
      exact Fin.castSucc_ne_last i (h he)
  · rintro ⟨h,ha⟩ i j he
    revert j
    refine Fin.lastCases ?_ ?_ i
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · intro _;rfl
      · intro b hb
        rw [freePinPhysicalJoin_new,freePinPhysicalJoin_parent] at hb
        exact False.elim (ha (tupleCloud_mem _ _ |>.2 ⟨b,hb.symm⟩))
    · intro b j
      refine Fin.lastCases ?_ ?_ j
      · intro hb;rw [freePinPhysicalJoin_parent,freePinPhysicalJoin_new] at hb
        exact False.elim (ha (tupleCloud_mem _ _ |>.2 ⟨b,hb⟩))
      · intro c hb;rw [freePinPhysicalJoin_parent,freePinPhysicalJoin_parent] at hb
        rw [h hb]

theorem actualFreePinSlice_coeff (m:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (a:Site) (p:FreeTupleIndex m→ℤ):
    actualFreeTupleSeq m (pinSlice a g) (pinSlice_l2 g a hg) p=
      (↑(Real.sqrt ((m+1:ℕ):ℝ)):ℂ)*actualFreeTupleSeq (m+1) g hg (freePinJoin p (jointIndexEquiv.symm a)):=by
  classical
  change tupleZeroExtension (pinSlice a g) (freeTupleIndexEquiv m p)=
    (↑(Real.sqrt ((m+1:ℕ):ℝ)):ℂ)*tupleZeroExtension g (freePinPhysicalJoin p a)
  by_cases h:Function.Injective (freeTupleIndexEquiv m p)
  · by_cases ha:a∈tupleCloud (freeTupleIndexEquiv m p)
    · unfold tupleZeroExtension
      rw [if_pos h,if_neg (fun hh=>((freePinPhysicalJoin_injective p a).1 hh).2 ha)]
      unfold pinSlice;rw [if_pos ha,zero_div,mul_zero]
    · unfold tupleZeroExtension
      rw [if_pos h,if_pos ((freePinPhysicalJoin_injective p a).2 ⟨h,ha⟩),freePinPhysicalJoin_cloud]
      unfold pinSlice;rw [if_neg ha]
      have hF:(((m+1).factorial:ℕ):ℝ)=(m+1:ℕ)*(m.factorial:ℝ):=by rw [Nat.factorial_succ];push_cast;rfl
      rw [hF,Real.sqrt_mul (by positivity),Complex.ofReal_mul]
      have h1:(↑(Real.sqrt ((m+1:ℕ):ℝ)):ℂ)≠0:=by exact_mod_cast (Real.sqrt_ne_zero'.2 (by positivity:0<((m+1:ℕ):ℝ)))
      have h2:(↑(Real.sqrt (m.factorial:ℝ)):ℂ)≠0:=by exact_mod_cast (Real.sqrt_ne_zero'.2 (by exact_mod_cast Nat.factorial_pos m))
      field_simp
  · unfold tupleZeroExtension
    rw [if_neg h,if_neg (fun hh=>h ((freePinPhysicalJoin_injective p a).1 hh).1),mul_zero]

theorem actualFreePinSlice_spectrum (m:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (a:Site):
    freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a g) (pinSlice_l2 g a hg))=
      (↑(Real.sqrt ((m+1:ℕ):ℝ)):ℂ)•freePinPartialLp (jointIndexEquiv.symm a) (freeTupleSpectrum (actualFreeTupleSeq (m+1) g hg)):=by
  apply mFourierBasis.repr.injective
  rw [map_smul]
  change mFourierBasis.repr (mFourierBasis.repr.symm _)=_
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext;funext p
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,freePinPartialPhysicalCoeff,actualFreePinSlice_coeff]

#print axioms actualFreePinSlice_coeff
#print axioms actualFreePinSlice_spectrum
end
end ASEPTwoPin
