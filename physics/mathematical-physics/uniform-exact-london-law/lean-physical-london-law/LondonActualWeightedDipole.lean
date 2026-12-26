import LondonActualIonicPenalty
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000

variable {ι:Type*} [Fintype ι]

def weightedSq (w p:ι→ℝ):ℝ:=∑ i,w i*(p i)^2

def tensorPair (T:ι→ι→ℝ) (p q:ι→ℝ):ℝ:=∑ i,∑ j,p i*T i j*q j

lemma actual_weighted_sq_nonneg (w p:ι→ℝ) (hw:∀i,0≤w i):
    0≤weightedSq w p:=Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) (sq_nonneg _))

lemma actual_weighted_sq_zero (w p:ι→ℝ) (hw:∀i,0<w i) (h:weightedSq w p=0):
    p=0:=by
  funext i
  change p i=0
  have H:w i*(p i)^2≤weightedSq w p:=Finset.single_le_sum (f:=fun j=>w j*(p j)^2)
    (fun j _=>mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ i)
  rw [h] at H
  have hp:(p i)^2≤0:=nonpos_of_mul_nonpos_right H (hw i)
  nlinarith [sq_nonneg (p i)]

lemma actual_weighted_sq_smul (w p:ι→ℝ) (c:ℝ):
    weightedSq w (fun i=>c*p i)=c^2*weightedSq w p:=by
  unfold weightedSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma actual_weighted_sq_parallelogram (w p q:ι→ℝ):
    weightedSq w (fun i=>p i+q i)+weightedSq w (fun i=>p i-q i)=
      2*(weightedSq w p+weightedSq w q):=by
  unfold weightedSq
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma actual_tensor_pair_symm (T:ι→ι→ℝ) (hT:∀ i j,T i j=T j i) (p q:ι→ℝ):
    tensorPair T p q=tensorPair T q p:=by
  unfold tensorPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hT j i]
  ring

lemma actual_tensor_pair_scale (T:ι→ι→ℝ) (p q:ι→ℝ) (a b:ℝ):
    tensorPair T (fun i=>a*p i) (fun i=>b*q i)=a*b*tensorPair T p q:=by
  unfold tensorPair
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma actual_tensor_pair_polarization (T:ι→ι→ℝ) (hT:∀ i j,T i j=T j i)
    (p q:ι→ℝ):
    tensorPair T (fun i=>p i+q i) (fun i=>p i+q i)-
      tensorPair T (fun i=>p i-q i) (fun i=>p i-q i)=4*tensorPair T p q:=by
  have H := actual_tensor_pair_symm T hT q p
  unfold tensorPair at H ⊢
  rw [←Finset.sum_sub_distrib]
  simp only [←Finset.sum_sub_distrib]
  have E:(∑ i,∑ j,((p i+q i)*T i j*(p j+q j)-(p i-q i)*T i j*(p j-q j)))=
      2*((∑ i,∑ j,p i*T i j*q j)+(∑ i,∑ j,q i*T i j*p j)):=by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [E,H]
  ring

/-- Physical dipole-smearing readout: same Coulomb form for full and
individual blobs, both positive and bounded by the physical disjoint
L² norm. Subtract the diagonal self contribution, not absolute rows. -/
theorem actual_dipole_offdiagonal_quad (w:ι→ℝ) (T:ι→ι→ℝ) (D self:(ι→ℝ)→ℝ)
    {C:ℝ} (hD:∀p,0≤D p ∧ D p≤C*weightedSq w p)
    (hSelf:∀p,0≤self p ∧ self p≤C*weightedSq w p)
    (hExact:∀p,D p=self p+(1/2:ℝ)*tensorPair T p p):
    ∀p,|tensorPair T p p|≤2*C*weightedSq w p:=by
  intro p
  obtain ⟨h0,h1⟩:=hD p
  obtain ⟨h2,h3⟩:=hSelf p
  apply abs_le.mpr
  constructor <;> linarith only [h0,h1,h2,h3,hExact p]

/-- Dimension-independent weighed tensor estimate via true
polarization and separate normalization of its two input vectors. -/
theorem actual_weighted_tensor_bilinear (w:ι→ℝ) (T:ι→ι→ℝ) {C:ℝ}
    (hw:∀i,0<w i) (hC:0≤C) (hSym:∀ i j,T i j=T j i)
    (hQ:∀p,|tensorPair T p p|≤C*weightedSq w p) (p q:ι→ℝ):
    |tensorPair T p q|≤C*Real.sqrt (weightedSq w p)*Real.sqrt (weightedSq w q):=by
  have hp:=actual_weighted_sq_nonneg w p (fun i=>(hw i).le)
  have hq:=actual_weighted_sq_nonneg w q (fun i=>(hw i).le)
  by_cases hp0:weightedSq w p=0
  · have E:=actual_weighted_sq_zero w p hw hp0
    subst p
    simp [tensorPair,weightedSq]
  by_cases hq0:weightedSq w q=0
  · have E:=actual_weighted_sq_zero w q hw hq0
    subst q
    simp [tensorPair,weightedSq]
  have hp':0<weightedSq w p:=lt_of_le_of_ne hp (Ne.symm hp0)
  have hq':0<weightedSq w q:=lt_of_le_of_ne hq (Ne.symm hq0)
  let a:=Real.sqrt (weightedSq w p)
  let b:=Real.sqrt (weightedSq w q)
  have ha:0<a:=Real.sqrt_pos.2 hp'
  have hb:0<b:=Real.sqrt_pos.2 hq'
  let u:=fun i=>a⁻¹*p i
  let v:=fun i=>b⁻¹*q i
  have hu:weightedSq w u=1:=by
    rw [actual_weighted_sq_smul]
    have ha2:a^2=weightedSq w p:=Real.sq_sqrt hp
    rw [←ha2]
    field_simp
  have hv:weightedSq w v=1:=by
    rw [actual_weighted_sq_smul]
    have hb2:b^2=weightedSq w q:=Real.sq_sqrt hq
    rw [←hb2]
    field_simp
  have H:=abs_sub (tensorPair T (fun i=>u i+v i) (fun i=>u i+v i))
    (tensorPair T (fun i=>u i-v i) (fun i=>u i-v i))
  rw [actual_tensor_pair_polarization T hSym u v,abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ))] at H
  have H':4*|tensorPair T u v|≤C*(weightedSq w (fun i=>u i+v i)+weightedSq w (fun i=>u i-v i)):=by
    rw [mul_add]
    linarith only [H,hQ (fun i=>u i+v i),hQ (fun i=>u i-v i)]
  rw [actual_weighted_sq_parallelogram,hu,hv] at H'
  have hUV:|tensorPair T u v|≤C:=by linarith
  have Ep:p=(fun i=>a*u i):=by
    funext i
    unfold u
    field_simp
  have Eq:q=(fun i=>b*v i):=by
    funext i
    unfold v
    field_simp
  have E:tensorPair T p q=a*b*tensorPair T u v:=by
    conv_lhs => rw [Ep,Eq]
    exact actual_tensor_pair_scale T u v a b
  rw [E,abs_mul,abs_of_pos (mul_pos ha hb)]
  have hmul:=mul_le_mul_of_nonneg_left hUV (mul_nonneg ha.le hb.le)
  change _≤C*a*b
  nlinarith only [hmul]

#print axioms actual_weighted_sq_zero
#print axioms actual_tensor_pair_polarization
#print axioms actual_dipole_offdiagonal_quad
#print axioms actual_weighted_tensor_bilinear
end
end LondonLower
