import NashJointModel
import NashVarianceConvergence
import Mathlib.Analysis.PSeries
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence

def positiveRay (i : ℤ) (n : ℕ) : LineEdge := ⟨(i,i+(n:ℤ)+1),by omega⟩
def negativeRay (i : ℤ) (n : ℕ) : LineEdge := ⟨(i-(n:ℤ)-1,i),by omega⟩

lemma positiveRay_inj (i : ℤ) : Function.Injective (positiveRay i) := by
  intro a b h
  have E := congrArg (fun e : LineEdge=>e.val.2) h
  change i+(a:ℤ)+1=i+(b:ℤ)+1 at E
  omega

lemma negativeRay_inj (i : ℤ) : Function.Injective (negativeRay i) := by
  intro a b h
  have E := congrArg (fun e : LineEdge=>e.val.1) h
  change i-(a:ℤ)-1=i-(b:ℤ)-1 at E
  omega

@[simp] lemma positiveRay_distance (i : ℤ) (n : ℕ) :
    lineDistance (positiveRay i n)=(n:ℝ)+1 := by
  change (((i+(n:ℤ)+1:ℤ):ℝ))-(i:ℝ)=_
  push_cast; ring

@[simp] lemma negativeRay_distance (i : ℤ) (n : ℕ) :
    lineDistance (negativeRay i n)=(n:ℝ)+1 := by
  change (i:ℝ)-(((i-(n:ℤ)-1:ℤ):ℝ))=_
  push_cast; ring

def centeredEdge (α β : ℝ) (e : LineEdge) (J : Disorder) : ℝ :=
  J e-β*lineVariance α e

lemma centeredEdge_law (α β : ℝ) (e : LineEdge) :
    MeasurePreserving (centeredEdge α β e) (disorderLaw α β) (gaussianReal 0 (lineVariance α e)) := by
  let m := β*lineVariance α e
  have HM := measurePreserving_eval_infinitePi (edgeGaussian α β) e
  have hv : MeasurePreserving (fun x : ℝ=>x-m)
      (edgeGaussian α β e) (gaussianReal 0 (lineVariance α e)) := by
    refine ⟨measurable_id.sub measurable_const,?_⟩
    change (gaussianReal m (lineVariance α e)).map (fun x=>x+(-m))=_
    rw [gaussianReal_map_add_const,add_neg_cancel]
  exact hv.comp HM

lemma centeredEdge_indep (α β : ℝ) :
    iIndepFun (centeredEdge α β) (disorderLaw α β) := by
  have I : iIndepFun (fun e (J : Disorder)=>J e) (disorderLaw α β) :=
    iIndepFun_infinitePi (μ:=edgeGaussian α β) (X:=fun _=>id) (fun _=>measurable_id)
  exact I.comp (fun e (x : ℝ)=>x-β*lineVariance α e) (fun _=>measurable_id.sub measurable_const)

lemma centeredEdge_memLp (α β : ℝ) (e : LineEdge) :
    MemLp (centeredEdge α β e) 2 (disorderLaw α β) := by
  have H := centeredEdge_law α β e
  have Q : MemLp (id : ℝ→ℝ) 2 (gaussianReal 0 (lineVariance α e)) := by
    exact memLp_id_gaussianReal' _ (by norm_num)
  rw [← H.map_eq] at Q
  exact Q.comp_of_map H.measurable.aemeasurable

lemma centeredEdge_mean (α β : ℝ) (e : LineEdge) :
    (∫ J,centeredEdge α β e J ∂disorderLaw α β)=0 := by
  have H := centeredEdge_law α β e
  rw [← integral_id_gaussianReal (μ:=0) (v:=lineVariance α e),← H.map_eq]
  exact (integral_map (f:=fun x : ℝ=>x) H.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm

lemma centeredEdge_variance (α β : ℝ) (e : LineEdge) :
    variance (centeredEdge α β e) (disorderLaw α β) = lineVariance α e := by
  have H := centeredEdge_law α β e
  rw [← variance_id_gaussianReal (μ:=0) (v:=lineVariance α e),← H.map_eq,
    variance_map measurable_id.aemeasurable H.measurable.aemeasurable]
  rfl

def distanceCutoffSum (i : ℤ) (J : Disorder) (R : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (R+1), (J (positiveRay i j)+J (negativeRay i j))

lemma oneRay_converges (α β : ℝ) (ha : 1<α) (ray : ℕ→LineEdge)
    (hi : Function.Injective ray) (hr : ∀ n,lineDistance (ray n)=(n:ℝ)+1) :
    ∀ᵐ J ∂disorderLaw α β, ∃ x : ℝ,
      Tendsto (fun n=>∑ j ∈ Finset.range (n+1), J (ray j)) atTop (𝓝 x) := by
  let X : ℕ → Disorder → ℝ := centeredEdge α β ∘ ray
  have hS : Summable (fun n=>lineDistance (ray n)^(-α)) := by
    simp_rw [hr]
    have H := Real.summable_nat_rpow.mpr (show -α < -1 by linarith)
    have H' := (summable_nat_add_iff 1).mpr H
    simpa [Nat.cast_add] using H'
  have hv : Summable (fun n=>variance (X n) (disorderLaw α β)) := by
    simp_rw [X,Function.comp_apply,centeredEdge_variance]
    exact hS.mul_left 4
  have hmean : Summable (fun n=>β*lineVariance α (ray n)) := (hS.mul_left 4).mul_left β
  have A := independent_summable_variance_ae ((centeredEdge_indep α β).precomp hi)
     (fun n=>centeredEdge_memLp α β (ray n)) (fun n=>(centeredEdge_law α β (ray n)).measurable.stronglyMeasurable)
     (fun n=>centeredEdge_mean α β (ray n)) hv
  filter_upwards [A] with J hJ
  obtain ⟨x,hx⟩ := hJ
  have H := hmean.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨x+(∑' n, β*lineVariance α (ray n)),(hx.add H).congr (fun n=> ?_)⟩
  simp only [variancePartial,Finset.sum_apply,Function.comp_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact sub_add_cancel _ _

/-- Every symmetric-distance exterior field converges, simultaneously for all sites,
under the full Gaussian product law. Only means and variances are summable. -/
theorem gaussian_symmetric_fields_converge (α β : ℝ) (ha : 1<α) :
    ∀ᵐ J ∂disorderLaw α β, ∀ i : ℤ, ∃ h : ℝ,
      Tendsto (distanceCutoffSum i J) atTop (𝓝 h) := by
  apply ae_all_iff.mpr
  intro i
  have U := oneRay_converges α β ha (positiveRay i) (positiveRay_inj i) (positiveRay_distance i)
  have V := oneRay_converges α β ha (negativeRay i) (negativeRay_inj i) (negativeRay_distance i)
  filter_upwards [U,V] with J hJ hK
  obtain ⟨u,hu⟩ := hJ
  obtain ⟨v,hv⟩ := hK
  refine ⟨u+v,(hu.add hv).congr (fun n=> ?_)⟩
  exact (Finset.sum_add_distrib ..).symm

#print axioms gaussian_symmetric_fields_converge
end NishimoriCoexistence
