import ASEPActualFreeTupleMoveOrbit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

abbrev FreeAxisDirection (n:ℕ):=FreeTupleIndex n×Bool
def freeAxisSign (s:Bool):ℤ:=if s then 1 else -1
def freeAxisStep {n:ℕ} (a:FreeAxisDirection n):FreeTupleIndex n→ℤ:=Pi.single a.1 (freeAxisSign a.2)
def absoluteFreeAxisMove {n:ℕ} (a:FreeAxisDirection n) (k:FreeTupleIndex n→ℤ):AbsoluteTupleMove n:=by
  let x:=freeTupleIndexEquiv n k
  let y:=freeTupleIndexEquiv n (k+freeAxisStep a) a.1.1
  refine ⟨(x,a.1.1,y),?_⟩
  rcases a with ⟨⟨i,j⟩,b⟩
  fin_cases j <;> cases b <;> simp [x,y,freeTupleIndexEquiv,jointIndexEquiv,freeAxisStep,freeAxisSign,neighbor,Pi.add_apply,Pi.single_apply] <;> omega

theorem absoluteFreeAxisMove_after {n:ℕ} (a:FreeAxisDirection n) (k:FreeTupleIndex n→ℤ):
    absoluteTupleAfter (absoluteFreeAxisMove a k)=freeTupleIndexEquiv n (k+freeAxisStep a):=by
  classical
  funext i
  by_cases h:i=a.1.1
  · subst i
    change Function.update (freeTupleIndexEquiv n k) a.1.1 (freeTupleIndexEquiv n (k+freeAxisStep a) a.1.1) a.1.1=_
    rw [Function.update_self]
  · change Function.update (freeTupleIndexEquiv n k) a.1.1 (freeTupleIndexEquiv n (k+freeAxisStep a) a.1.1) i=_
    rw [Function.update_of_ne h]
    apply Prod.ext <;> simp [freeTupleIndexEquiv,jointIndexEquiv,freeAxisStep,Pi.add_apply,Pi.single_apply,Prod.ext_iff,h]
theorem absoluteFreeAxisMove_injective (n:ℕ):
    Function.Injective (fun a:FreeAxisDirection n×(FreeTupleIndex n→ℤ)=>absoluteFreeAxisMove a.1 a.2):=by
  intro a b h
  change absoluteFreeAxisMove a.1 a.2=absoluteFreeAxisMove b.1 b.2 at h
  have hk: a.2=b.2:=(freeTupleIndexEquiv n).injective (congrArg (fun m:AbsoluteTupleMove n=>m.val.1) h)
  have hi:a.1.1.1=b.1.1.1:=congrArg (fun m:AbsoluteTupleMove n=>m.val.2.1) h
  have hfull: a.2+freeAxisStep a.1=b.2+freeAxisStep b.1:=by
    apply (freeTupleIndexEquiv n).injective
    rw [←absoluteFreeAxisMove_after,←absoluteFreeAxisMove_after,h]
  rw [hk] at hfull
  have hs:=add_left_cancel hfull
  have ha:=congrFun hs a.1.1
  have hb:=congrFun hs b.1.1
  have hpos:freeAxisSign a.1.2≠0:=by cases a.1.2 <;> simp [freeAxisSign]
  have haa:a.1.1=b.1.1:=by
    by_contra hn
    simp [freeAxisStep,Pi.single_apply,Ne.symm hn] at ha
    exact hpos ha
  have hs':freeAxisSign a.1.2=freeAxisSign b.1.2:=by simpa [freeAxisStep,Pi.single_apply,haa] using ha
  have hb':a.1.2=b.1.2:=by
    cases ea:a.1.2 <;> cases eb:b.1.2 <;> simp [ea,eb,freeAxisSign] at hs' ⊢
  exact Prod.ext (Prod.ext haa hb') hk

theorem absoluteFreeAxisMove_surjective (n:ℕ):
    Function.Surjective (fun a:FreeAxisDirection n×(FreeTupleIndex n→ℤ)=>absoluteFreeAxisMove a.1 a.2):=by
  intro m
  let k:FreeTupleIndex n→ℤ:=(freeTupleIndexEquiv n).symm m.val.1
  have hk:freeTupleIndexEquiv n k=m.val.1:=(freeTupleIndexEquiv n).apply_symm_apply _
  let i:=m.val.2.1
  let x:=m.val.1 i
  let y:=m.val.2.2
  have hz:neighbor x y:=m.property
  have hh:∃ j:Fin 4,neighborAt x j=y:=by
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (neighbor_mem x y hz)
    exact ⟨j,hj⟩
  obtain ⟨j,hj⟩:=hh
  have hfinish (a:FreeAxisDirection n) (ha:a.1.1=i)
      (hy:freeTupleIndexEquiv n (k+freeAxisStep a) i=y):
      absoluteFreeAxisMove a k=m:=by
    apply Subtype.ext
    exact Prod.ext hk (Prod.ext ha (by change freeTupleIndexEquiv n (k+freeAxisStep a) a.1.1=y;rw [ha,hy]))
  have hx0:k (i,0)=x.1:=congrArg Prod.fst (congrFun hk i)
  have hx1:k (i,1)=x.2:=congrArg Prod.snd (congrFun hk i)
  fin_cases j
  · refine ⟨(((i,0),true),k),hfinish _ rfl ?_⟩
    change freeTupleIndexEquiv n (k+freeAxisStep ((i,0),true)) i=y
    rw [←hj]
    simp [freeTupleIndexEquiv,jointIndexEquiv,freeAxisStep,freeAxisSign,neighborAt,Pi.add_apply,hx0,hx1]
  · refine ⟨(((i,0),false),k),hfinish _ rfl ?_⟩
    change freeTupleIndexEquiv n (k+freeAxisStep ((i,0),false)) i=y
    rw [←hj]
    simp [freeTupleIndexEquiv,jointIndexEquiv,freeAxisStep,freeAxisSign,neighborAt,Pi.add_apply,hx0,hx1]
    omega
  · refine ⟨(((i,1),true),k),hfinish _ rfl ?_⟩
    change freeTupleIndexEquiv n (k+freeAxisStep ((i,1),true)) i=y
    rw [←hj]
    simp [freeTupleIndexEquiv,jointIndexEquiv,freeAxisStep,freeAxisSign,neighborAt,Pi.add_apply,hx0,hx1]
  · refine ⟨(((i,1),false),k),hfinish _ rfl ?_⟩
    change freeTupleIndexEquiv n (k+freeAxisStep ((i,1),false)) i=y
    rw [←hj]
    simp [freeTupleIndexEquiv,jointIndexEquiv,freeAxisStep,freeAxisSign,neighborAt,Pi.add_apply,hx0,hx1]
    omega

def absoluteFreeAxisEquiv (n:ℕ):FreeAxisDirection n×(FreeTupleIndex n→ℤ)≃AbsoluteTupleMove n:=
  Equiv.ofBijective _ ⟨absoluteFreeAxisMove_injective n,absoluteFreeAxisMove_surjective n⟩

#print axioms absoluteFreeAxisMove_after
#print axioms absoluteFreeAxisMove_injective
#print axioms absoluteFreeAxisEquiv
end
end ASEPTwoPin
