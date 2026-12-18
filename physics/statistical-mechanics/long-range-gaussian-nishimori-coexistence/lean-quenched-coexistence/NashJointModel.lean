import NashProductGauge
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

abbrev LineEdge := {p : ℤ×ℤ // p.1<p.2}
abbrev Disorder := LineEdge → ℝ
abbrev InfiniteSpin := Spin ℤ
abbrev Joint := Disorder × InfiniteSpin
abbrev CompactJoint := (LineEdge → EReal) × InfiniteSpin

def edgeMove (t : ℤ) : LineEdge ≃ LineEdge where
  toFun e := ⟨(e.val.1+t,e.val.2+t),add_lt_add_right e.property t⟩
  invFun e := ⟨(e.val.1-t,e.val.2-t),sub_lt_sub_right e.property t⟩
  left_inv e := Subtype.ext (by simp)
  right_inv e := Subtype.ext (by simp)

def disorderMove {D : Type*} (t : ℤ) (J : LineEdge→D) : LineEdge→D :=
  fun e=>J (edgeMove t e)

def jointMove {D : Type*} (t : ℤ) (p : (LineEdge→D)×InfiniteSpin) : (LineEdge→D)×InfiniteSpin :=
  (disorderMove t p.1,fun i=>p.2 (i+t))

lemma jointMove_continuous {D : Type*} [TopologicalSpace D] (t : ℤ) :
    Continuous (jointMove t : ((LineEdge→D)×InfiniteSpin)→_) :=
  (continuous_pi fun e=>(continuous_apply (edgeMove t e)).comp continuous_fst).prodMk
    (continuous_pi fun i=>(continuous_apply (i+t)).comp continuous_snd)

def lineDistance (e : LineEdge) : ℝ := (e.val.2:ℝ)-e.val.1

lemma lineDistance_pos (e : LineEdge) : 0<lineDistance e := by
  unfold lineDistance
  exact sub_pos.mpr (by exact_mod_cast e.property)

@[simp] lemma lineDistance_move (t : ℤ) (e : LineEdge) :
    lineDistance (edgeMove t e)=lineDistance e := by
  change ((e.val.2+t:ℤ):ℝ)-((e.val.1+t:ℤ):ℝ) = _
  push_cast
  unfold lineDistance
  ring

def lineVariance (α : ℝ) (e : LineEdge) : ℝ≥0 :=
  ⟨4*lineDistance e ^ (-α), mul_nonneg (by norm_num) (Real.rpow_nonneg (lineDistance_pos e).le _)⟩

def edgeGaussian (α β : ℝ) (e : LineEdge) : Measure ℝ :=
  gaussianReal (β*lineVariance α e) (lineVariance α e)

instance (α β : ℝ) (e : LineEdge) : IsProbabilityMeasure (edgeGaussian α β e) := by
  unfold edgeGaussian; infer_instance

def disorderLaw (α β : ℝ) : Measure Disorder :=
  Measure.infinitePi (edgeGaussian α β)

instance (α β : ℝ) : IsProbabilityMeasure (disorderLaw α β) := by
  unfold disorderLaw; infer_instance

lemma disorderMove_preserving (α β : ℝ) (t : ℤ) :
    MeasurePreserving (disorderMove t : Disorder→Disorder) (disorderLaw α β) (disorderLaw α β) := by
  refine ⟨measurable_pi_lambda _ (fun e=>measurable_pi_apply _),?_⟩
  let e := (edgeMove t).symm
  have H := Measure.infinitePi_map_piCongrLeft (edgeGaussian α β) e
  have hv (z : LineEdge) : edgeGaussian α β (e z)=edgeGaussian α β z := by
    have hdist : lineDistance (e z)=lineDistance z := by
      simp only [e]; rw [← lineDistance_move t ((edgeMove t).symm z),Equiv.apply_symm_apply]
    simp only [edgeGaussian,lineVariance,hdist]
  simp_rw [hv] at H
  have E : (MeasurableEquiv.piCongrLeft (fun _ : LineEdge=>ℝ) e : Disorder→Disorder)
      = disorderMove t := by
    funext J a
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,e,disorderMove]
  rw [E] at H
  exact H

def compactDisorder (J : Disorder) : LineEdge→EReal := fun e => J e

def compactJoint (p : Joint) : CompactJoint := (compactDisorder p.1,p.2)

def realJoint (p : CompactJoint) : Joint := (fun e=>EReal.toReal (p.1 e),p.2)

lemma compactDisorder_continuous : Continuous compactDisorder :=
  continuous_pi fun e=>continuous_coe_real_ereal.comp (continuous_apply e)

lemma compactJoint_continuous : Continuous compactJoint :=
  (compactDisorder_continuous.comp continuous_fst).prodMk continuous_snd

lemma realJoint_measurable : Measurable realJoint :=
  (measurable_pi_lambda _ (fun e=>((measurable_pi_apply e).comp measurable_fst).ereal_toReal)).prodMk measurable_snd

@[simp] lemma realJoint_compactJoint (p : Joint) : realJoint (compactJoint p)=p := by
  rcases p with ⟨J,x⟩
  simp [realJoint,compactJoint,compactDisorder]

@[simp] lemma realJoint_move (t : ℤ) (p : CompactJoint) :
    realJoint (jointMove t p)=jointMove t (realJoint p) := rfl

lemma actual_compact_type : Nonempty (CompactSpace CompactJoint) := ⟨inferInstance⟩

def insideSite {n : ℕ} (j : Fin n) : ℤ := j.val

def internalEdge {n : ℕ} : LocalEdge n ↪ LineEdge where
  toFun e := ⟨(insideSite e.val.1,insideSite e.val.2),by
    change ((e.val.1.val:ℕ):ℤ)<((e.val.2.val:ℕ):ℤ)
    exact_mod_cast (show e.val.1.val<e.val.2.val from e.property)⟩
  inj' := by
    intro a b he
    have h := congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · have H := congrArg Prod.fst h
      change ((a.val.1.val:ℕ):ℤ)=((b.val.1.val:ℕ):ℤ) at H
      exact_mod_cast H
    · have H := congrArg Prod.snd h
      change ((a.val.2.val:ℕ):ℤ)=((b.val.2.val:ℕ):ℤ) at H
      exact_mod_cast H

def internalDisorder (n : ℕ) (J : Disorder) : LocalEdge n→ℝ := fun e=>J (internalEdge e)

lemma internalDisorder_actual (n : ℕ) (α β : ℝ) :
    MeasurePreserving (internalDisorder n) (disorderLaw α β) (physicalLaw n α β) := by
  refine ⟨measurable_pi_lambda _ (fun e =>measurable_pi_apply _),?_⟩
  let J := disorderLaw α β
  have M (i : LineEdge) : Measurable (fun x : Disorder=>x i) := measurable_pi_apply i
  have I : iIndepFun (fun i (x : Disorder)=>x i) J :=
    iIndepFun_infinitePi (μ:=edgeGaussian α β) (X:=fun _ => id) (fun _=>measurable_id)
  have II := I.precomp (internalEdge (n:=n)).injective
  have H := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i : LocalEdge n=>M (internalEdge i))).mp II
  have HS (i : LocalEdge n) : J.map (fun x=>x (internalEdge i)) = edgeGaussian α β (internalEdge i) :=
    (measurePreserving_eval_infinitePi (edgeGaussian α β) (internalEdge i)).map_eq
  simp_rw [HS] at H
  rw [Measure.infinitePi_eq_pi] at H
  change J.map (fun (x : Disorder) (i : LocalEdge n) => x (internalEdge i)) = _
  rw [H]
  unfold physicalLaw
  congr 1

#print axioms internalDisorder_actual
#print axioms disorderMove_preserving
end NishimoriCoexistence
