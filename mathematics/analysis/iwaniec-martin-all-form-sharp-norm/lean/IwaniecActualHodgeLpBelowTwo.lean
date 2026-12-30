import IwaniecActualHodgeSchwartzBelowTwo
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped ENNReal SchwartzMap
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)
variable (p q:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)] [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal q)]
variable (hpq:p.HolderConjugate q) (hq:2<q)
local notation "L" => Lp W (ENNReal.ofReal p) (volume:Measure V)

theorem actual_Hodge_Lp_below_exists :
    ∃ T:L→L[ℂ]L,‖T‖≤q-1 ∧ ∀ f:S,
      T (f.toLp (ENNReal.ofReal p) volume)=actualHodgeSchwartzBelow p q hpq hq f := by
  let a : S→ₗ[ℂ]L := (SchwartzMap.toLpCLM ℂ W (ENNReal.ofReal p) volume).toLinearMap
  let D:=LinearMap.range a
  let e:=LinearEquiv.ofInjective a (SchwartzMap.injective_toLp (ENNReal.ofReal p) volume)
  have hd:DenseRange (D.subtypeL : D→L) := by
    have he:Set.range (D.subtypeL : D→L)=Set.range a := by
      ext x; simp [D]
    have h:DenseRange (fun f:S=> f.toLp (ENNReal.ofReal p) (volume:Measure V)):=actual_schwartz_dense_Lp _ (by simp)
    simpa only [DenseRange,he] using h
  let A:D→ₗ[ℂ]L := (actualHodgeSchwartzBelowLinear p q hpq hq).comp e.symm.toLinearMap
  have hA (x:D):‖A x‖≤(q-1)*‖x‖ := by
    let f:=e.symm x
    have hx:a f=(x:L):=congrArg Subtype.val (e.apply_symm_apply x)
    change ‖actualHodgeSchwartzBelow p q hpq hq f‖≤(q-1)*‖(x:L)‖
    rw [←hx]
    exact actual_Hodge_Schwartz_below_bound p q hpq hq f
  let B:=A.mkContinuous (q-1) hA
  have hi:Isometry (D.subtypeL : D→L) := fun x y=>rfl
  let T:=B.extend D.subtypeL hd hi.isUniformInducing
  have hT (x:D):T x=A x:=B.extend_eq D.subtypeL hd hi.isUniformInducing x
  refine ⟨T,ContinuousLinearMap.opNorm_le_bound T (by linarith) (fun x=>?_),?_⟩
  · apply hd.induction_on (p:=fun z=>‖T z‖≤(q-1)*‖z‖) x
      (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm))
    intro y
    change ‖T y‖≤(q-1)*‖(y:L)‖
    rw [hT]
    exact hA y
  · intro f
    change T ((e f:D):L)=_
    rw [hT]
    change (actualHodgeSchwartzBelowLinear p q hpq hq) (e.symm (e f))=_
    rw [e.symm_apply_apply]
    rfl

def actualHodgeLpBelow : L→L[ℂ]L:=Classical.choose (actual_Hodge_Lp_below_exists (n:=n) p q hpq hq)

theorem actual_Hodge_Lp_below_upper : ‖actualHodgeLpBelow (n:=n) p q hpq hq‖≤q-1 :=
  (Classical.choose_spec (actual_Hodge_Lp_below_exists (n:=n) p q hpq hq)).1

theorem actual_Hodge_Lp_below_Schwartz (f:S) :
    actualHodgeLpBelow p q hpq hq (f.toLp (ENNReal.ofReal p) volume)=actualHodgeSchwartzBelow p q hpq hq f :=
  (Classical.choose_spec (actual_Hodge_Lp_below_exists (n:=n) p q hpq hq)).2 f

theorem actual_Hodge_Lp_below_Schwartz_ae (f:S) :
    actualHodgeLpBelow p q hpq hq (f.toLp (ENNReal.ofReal p) volume)=ᵐ[volume] actualHodgeL2 (f.toLp 2 volume) := by
  rw [actual_Hodge_Lp_below_Schwartz]
  exact actual_Hodge_Schwartz_below_ae p q hpq hq f

theorem actual_Hodge_Lp_below_intersection_ae (f:V→W) (hf:MemLp f (ENNReal.ofReal p) volume) (hf2:MemLp f 2 volume) :
    actualHodgeLpBelow p q hpq hq (hf.toLp f)=ᵐ[volume] actualHodgeL2 (hf2.toLp f) := by
  letI:MeasurableSpace W:=borel W
  letI:BorelSpace W:=⟨rfl⟩
  obtain ⟨g,_,hg,hg2⟩:=actual_joint_Schwartz_limit f (ENNReal.ofReal p) 2 (by simp) (by simp) hf hf2
  have hP:=(actualHodgeLpBelow (n:=n) p q hpq hq).continuous.continuousAt.tendsto.comp hg
  have h2:=(actualHodgeL2 (n:=n)).continuous.continuousAt.tendsto.comp hg2
  exact actual_Lp_joint_limit_ae _ _ _ _ hP h2 (fun j=>actual_Hodge_Lp_below_Schwartz_ae p q hpq hq (g j))

#print axioms IwaniecMartin.actual_Hodge_Lp_below_exists
#print axioms IwaniecMartin.actualHodgeLpBelow
#print axioms IwaniecMartin.actual_Hodge_Lp_below_upper
#print axioms IwaniecMartin.actual_Hodge_Lp_below_Schwartz
#print axioms IwaniecMartin.actual_Hodge_Lp_below_intersection_ae
end IwaniecMartin
