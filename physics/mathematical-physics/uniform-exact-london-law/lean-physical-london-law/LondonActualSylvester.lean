import LondonActualWeightedDipole
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace LondonLower
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 1500000

variable {ι:Type*} [Fintype ι]

def sylvesterCoeff (a:ι→ℝ) (K:ι→ι→ℝ) (i j:ι):ℝ:=K i j/(a i+a j)

def sylvesterWeighted (a:ι→ℝ) (K:ι→ι→ℝ) (i j:ι):ℝ:=
  Real.sqrt (a i)*sylvesterCoeff a K i j/Real.sqrt (a j)

def euclidSq (p:ι→ℝ):ℝ:=∑ i,(p i)^2

lemma actual_euclidSq_nonneg (p:ι→ℝ):0≤euclidSq p:=
  Finset.sum_nonneg (fun i _=>sq_nonneg _)

lemma actual_sylvester_identity (a:ι→ℝ) (K:ι→ι→ℝ) (ha:∀ i,0<a i):
    ∀ i j,a i*sylvesterCoeff a K i j+sylvesterCoeff a K i j*a j=K i j:=by
  intro i j
  have h:0<a i+a j:=add_pos (ha i) (ha j)
  unfold sylvesterCoeff
  field_simp [h.ne']
  <;> ring

/-- Exact trace after the canonical-boson normal ordering.
The half compensates the ordered pair indexing. -/
theorem actual_sylvester_trace (a:ι→ℝ) (K:ι→ι→ℝ)
    (ha:∀i,0<a i) (hK:∀i j,K i j=K j i):
    (∑ i,∑ j,a j*(sylvesterCoeff a K i j)^2)=
      (1/2:ℝ)*(∑ i,∑ j,(K i j)^2/(a i+a j)):=by
  let F:=fun i j=>a j*(sylvesterCoeff a K i j)^2
  have hSym:(∑ i,∑ j,F i j) = ∑ i,∑ j,a i*(sylvesterCoeff a K i j)^2:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold F sylvesterCoeff
    rw [hK j i,add_comm (a j) (a i)]
  have E:(∑ i,∑ j,F i j)+(∑ i,∑ j,a i*(sylvesterCoeff a K i j)^2)=
      ∑ i,∑ j,(K i j)^2/(a i+a j):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold F sylvesterCoeff
    have h:0<a i+a j:=add_pos (ha i) (ha j)
    field_simp [h.ne']
    <;> ring
  rw [←hSym] at E
  change (∑ i,∑ j,F i j)=_
  linarith

lemma actual_exp_integrable (a:ℝ) (ha:0<a):
    Integrable (fun t:ℝ=>Real.exp (-a*t)) (volume.restrict (Ioi 0)) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

lemma actual_exp_laplace (a:ℝ) (ha:0<a):
    (∫ t:ℝ in Ioi 0,Real.exp (-a*t))=1/a:=by
  have H:=integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  simpa only [mul_zero,Real.exp_zero,neg_div_neg_eq] using H

lemma actual_exp_finite_sum_integral (a c:ι→ℝ) (ha:∀i,0<a i):
    Integrable (fun t:ℝ=>∑ i,c i*Real.exp (-a i*t)) (volume.restrict (Ioi 0)) ∧
    (∫ t:ℝ in Ioi 0,∑ i,c i*Real.exp (-a i*t))=∑ i,c i/a i:=by
  have hi(i:ι):Integrable (fun t:ℝ=>c i*Real.exp (-a i*t)) (volume.restrict (Ioi 0)):=
    (actual_exp_integrable _ (ha i)).const_mul _
  refine ⟨integrable_finset_sum _ (fun i _=>hi i),?_⟩
  rw [integral_finset_sum _ (fun i _=>hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,actual_exp_laplace _ (ha i)]
  ring

def sylvLeft (a p:ι→ℝ) (t:ℝ) (i:ι):ℝ:=Real.sqrt (a i)*Real.exp (-a i*t)*p i

def sylvRight (a q:ι→ℝ) (t:ℝ) (i:ι):ℝ:=Real.exp (-a i*t)*q i/Real.sqrt (a i)

theorem actual_sylvester_left_sq_integral (a p:ι→ℝ) (ha:∀ i,0<a i):
    Integrable (fun t:ℝ=>euclidSq (sylvLeft a p t)) (volume.restrict (Ioi 0)) ∧
    (∫ t:ℝ in Ioi 0, euclidSq (sylvLeft a p t))=euclidSq p/2:=by
  have E:(fun t:ℝ=>euclidSq (sylvLeft a p t))=
      (fun t:ℝ=>∑ i,a i*(p i)^2*Real.exp (-(2*a i)*t)):=by
    funext t
    unfold euclidSq sylvLeft
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,mul_pow,Real.sq_sqrt (ha i).le,pow_two (Real.exp _),←Real.exp_add]
    have h:-a i*t+ -a i*t=-(2*a i)*t:=by ring
    rw [h];ring
  rw [E]
  obtain ⟨hi,he⟩:=actual_exp_finite_sum_integral (fun i=>2*a i) (fun i=>a i*(p i)^2) (fun i=>mul_pos (by norm_num) (ha i))
  refine ⟨hi,?_⟩
  rw [he]
  unfold euclidSq
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(ha i).ne']

theorem actual_sylvester_right_sq_integral (a q:ι→ℝ) (ha:∀ i,0<a i):
    Integrable (fun t:ℝ=>euclidSq (sylvRight a q t)) (volume.restrict (Ioi 0)) ∧
    (∫ t:ℝ in Ioi 0,euclidSq (sylvRight a q t))=∑ i,(q i)^2/(2*(a i)^2):=by
  have E:(fun t:ℝ=>euclidSq (sylvRight a q t))=
      (fun t:ℝ=>∑ i,(q i)^2/(a i)*Real.exp (-(2*a i)*t)):=by
    funext t
    unfold euclidSq sylvRight
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow,mul_pow,Real.sq_sqrt (ha i).le,pow_two (Real.exp _),←Real.exp_add]
    have h:-a i*t+ -a i*t=-(2*a i)*t:=by ring
    rw [h]
    ring
  rw [E]
  obtain ⟨hi,he⟩:=actual_exp_finite_sum_integral (fun i=>2*a i) (fun i=>(q i)^2/a i) (fun i=>mul_pos (by norm_num) (ha i))
  refine ⟨hi,?_⟩
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(ha i).ne']
  <;> ring

/-- Literal finite Laplace integral for the energy-weighted Sylvester
solution, not an assumed operator-norm estimate. -/
theorem actual_sylvester_pair_integral (a:ι→ℝ) (K:ι→ι→ℝ) (p q:ι→ℝ)
    (ha:∀i,0<a i):
    Integrable (fun t:ℝ=>tensorPair K (sylvLeft a p t) (sylvRight a q t)) (volume.restrict (Ioi 0)) ∧
    (∫ t:ℝ in Ioi 0,tensorPair K (sylvLeft a p t) (sylvRight a q t))=
      tensorPair (sylvesterWeighted a K) p q:=by
  let c:=fun i j=>Real.sqrt (a i)*p i*K i j*q j / Real.sqrt (a j)
  have E:(fun t:ℝ=>tensorPair K (sylvLeft a p t) (sylvRight a q t))=
    (fun t:ℝ=>∑ i,∑ j,c i j*Real.exp (-(a i+a j)*t)):=by
    funext t
    unfold tensorPair sylvLeft sylvRight c
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have H:-(a i+a j)*t= -a i*t+ -a j*t:=by ring
    rw [H,Real.exp_add]
    ring
  rw [E]
  have hI(i:ι):Integrable (fun t:ℝ=>∑ j,c i j*Real.exp (-(a i+a j)*t)) (volume.restrict (Ioi 0)):=
    (actual_exp_finite_sum_integral _ _ (fun j=>add_pos (ha i) (ha j))).1
  refine ⟨integrable_finset_sum _ (fun i _=>hI i),?_⟩
  rw [integral_finset_sum _ (fun i _=>hI i)]
  unfold tensorPair
  apply Finset.sum_congr rfl
  intro i _
  rw [(actual_exp_finite_sum_integral _ _ (fun j=>add_pos (ha i) (ha j))).2]
  apply Finset.sum_congr rfl
  intro j _
  unfold c sylvesterWeighted sylvesterCoeff
  ring

#print axioms actual_sylvester_identity
#print axioms actual_sylvester_trace
#print axioms actual_exp_finite_sum_integral
#print axioms actual_sylvester_left_sq_integral
#print axioms actual_sylvester_right_sq_integral
#print axioms actual_sylvester_pair_integral
end
end LondonLower
