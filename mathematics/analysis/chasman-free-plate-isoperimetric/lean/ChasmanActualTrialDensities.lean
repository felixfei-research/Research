import ChasmanActualTrialJets

namespace ChasmanFreePlate
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000

lemma actual_delta_symm {d:ℕ} (i j:Fin d):actualDelta i j=actualDelta j i:=by
  simp [actualDelta,eq_comm]

lemma actual_delta_sq {d:ℕ} (i j:Fin d):actualDelta i j^2=actualDelta i j:=by
  by_cases H:i=j<;>simp [actualDelta,H]

lemma actual_delta_sum {d:ℕ} (i:Fin d) (f:Fin d→ℝ):
    ∑ j,actualDelta i j*f j=f i:=by
  simp [actualDelta,ite_mul]

lemma actual_delta_sum_one {d:ℕ} (i:Fin d):∑ j,actualDelta i j=1:=by
  simpa using actual_delta_sum i (fun _=>1)

lemma actual_delta_sum_sq {d:ℕ} (i:Fin d):∑ j,actualDelta i j^2=1:=by
  simp_rw [actual_delta_sq]
  exact actual_delta_sum_one i

def actualTensorInner {d:ℕ}
    (F G:Fin d→Fin d→Fin d→ℝ):ℝ:=∑ i,∑ j,∑ k,F i j k*G i j k

def actualRank3 {d:ℕ} (e:Fin d→ℝ) (i j k:Fin d):ℝ:=e i*e j*e k
def actualD₁ {d:ℕ} (e:Fin d→ℝ) (i j k:Fin d):ℝ:=actualDelta i j*e k
def actualD₂ {d:ℕ} (e:Fin d→ℝ) (i j k:Fin d):ℝ:=actualDelta i k*e j
def actualD₃ {d:ℕ} (e:Fin d→ℝ) (i j k:Fin d):ℝ:=actualDelta j k*e i

lemma actual_tensor_inner_symm {d:ℕ} (F G:Fin d→Fin d→Fin d→ℝ):
    actualTensorInner F G=actualTensorInner G F:=by
  unfold actualTensorInner
  simp_rw [mul_comm]

lemma actual_tensor_inner_add_left {d:ℕ} (F G H:Fin d→Fin d→Fin d→ℝ):
    actualTensorInner (fun i j k=>F i j k+G i j k) H=actualTensorInner F H+actualTensorInner G H:=by
  unfold actualTensorInner
  simp_rw [add_mul,Finset.sum_add_distrib]

lemma actual_tensor_inner_scale_left {d:ℕ} (a:ℝ) (F G:Fin d→Fin d→Fin d→ℝ):
    actualTensorInner (fun i j k=>a*F i j k) G=a*actualTensorInner F G:=by
  unfold actualTensorInner
  simp_rw [mul_assoc,←Finset.mul_sum]

lemma actual_tensor_inner_add_right {d:ℕ} (F G H:Fin d→Fin d→Fin d→ℝ):
    actualTensorInner F (fun i j k=>G i j k+H i j k)=actualTensorInner F G+actualTensorInner F H:=by
  rw [actual_tensor_inner_symm F,actual_tensor_inner_add_left,actual_tensor_inner_symm G F,actual_tensor_inner_symm H F]

lemma actual_tensor_inner_scale_right {d:ℕ} (a:ℝ) (F G:Fin d→Fin d→Fin d→ℝ):
    actualTensorInner F (fun i j k=>a*G i j k)=a*actualTensorInner F G:=by
  rw [actual_tensor_inner_symm F,actual_tensor_inner_scale_left,actual_tensor_inner_symm G F]

lemma actual_rank3_norm {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualRank3 e) (actualRank3 e)=1:=by
  unfold actualTensorInner actualRank3
  have H(i j k:Fin d):e i*e j*e k*(e i*e j*e k)=e i^2*e j^2*e k^2:=by ring
  simp_rw [H,←Finset.mul_sum,he,mul_one]
  simp_rw [←Finset.mul_sum,he,mul_one]
  exact he

lemma actual_D1_norm {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualD₁ e) (actualD₁ e)=(d:ℝ):=by
  unfold actualTensorInner actualD₁
  have H(i j k:Fin d):actualDelta i j*e k*(actualDelta i j*e k)=actualDelta i j*e k^2:=by
    by_cases H:i=j<;>simp [actualDelta,H,pow_two]
  simp_rw [H,←Finset.mul_sum,he,mul_one,actual_delta_sum_one]
  simp

lemma actual_D2_norm {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualD₂ e) (actualD₂ e)=(d:ℝ):=by
  unfold actualTensorInner actualD₂
  have H(i j k:Fin d):actualDelta i k*e j*(actualDelta i k*e j)=e j^2*actualDelta i k:=by
    by_cases H:i=k<;>simp [actualDelta,H,pow_two]
  simp_rw [H,←Finset.mul_sum,actual_delta_sum_one,mul_one,he]
  simp

lemma actual_D3_norm {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualD₃ e) (actualD₃ e)=(d:ℝ):=by
  unfold actualTensorInner actualD₃
  have H(i j k:Fin d):actualDelta j k*e i*(actualDelta j k*e i)=e i^2*actualDelta j k:=by
    by_cases H:j=k<;>simp [actualDelta,H,pow_two]
  simp only [H]
  calc
    _=∑ i:Fin d,∑ j:Fin d,e i^2:=by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      rw [←Finset.mul_sum,actual_delta_sum_one,mul_one]
    _=(d:ℝ)*(∑ i,e i^2):=by simp [Finset.mul_sum]
    _=(d:ℝ):=by rw [he,mul_one]

lemma actual_D1_D2 {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualD₁ e) (actualD₂ e)=1:=by
  unfold actualTensorInner actualD₁ actualD₂
  have H(i j k:Fin d):actualDelta i j*e k*(actualDelta i k*e j)=
      (actualDelta i j*e j)*(actualDelta i k*e k):=by ring
  simp_rw [H,←Finset.mul_sum,actual_delta_sum]
  have H'(i j:Fin d):actualDelta i j*e j*e i=e i*(actualDelta i j*e j):=by ring
  simp_rw [H',←Finset.mul_sum,actual_delta_sum,←pow_two,he]

lemma actual_D1_D3 {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualD₁ e) (actualD₃ e)=1:=by
  unfold actualTensorInner actualD₁ actualD₃
  have H(i j k:Fin d):actualDelta i j*e k*(actualDelta j k*e i)=
      (actualDelta i j*e i)*(actualDelta j k*e k):=by ring
  simp_rw [H,←Finset.mul_sum,actual_delta_sum]
  have H'(i j:Fin d):actualDelta i j*e i*e j=e i*(actualDelta i j*e j):=by ring
  simp_rw [H',←Finset.mul_sum,actual_delta_sum,←pow_two,he]

lemma actual_D2_D3 {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualD₂ e) (actualD₃ e)=1:=by
  unfold actualTensorInner actualD₂ actualD₃
  have H(i j k:Fin d):actualDelta i k*e j*(actualDelta j k*e i)=
      (e i*e j)*(actualDelta i k*actualDelta j k):=by ring
  simp_rw [H,←Finset.mul_sum,actual_delta_sum]
  have H'(i j:Fin d):e i*e j*actualDelta j i=e i*(actualDelta i j*e j):=by
    rw [actual_delta_symm j i];ring
  simp_rw [H',←Finset.mul_sum,actual_delta_sum,←pow_two,he]

lemma actual_rank_D1 {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualRank3 e) (actualD₁ e)=1:=by
  unfold actualTensorInner actualRank3 actualD₁
  have H(i j k:Fin d):e i*e j*e k*(actualDelta i j*e k)=
      (e i*(actualDelta i j*e j))*e k^2:=by ring
  simp only [H]
  calc
    _=∑ i:Fin d,∑ j:Fin d,e i*(actualDelta i j*e j):=by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      rw [←Finset.mul_sum,he,mul_one]
    _=∑ i,e i^2:=by
      apply Finset.sum_congr rfl;intro i _
      rw [←Finset.mul_sum,actual_delta_sum,pow_two]
    _=1:=he

lemma actual_rank_D2 {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualRank3 e) (actualD₂ e)=1:=by
  unfold actualTensorInner actualRank3 actualD₂
  have H(i j k:Fin d):e i*e j*e k*(actualDelta i k*e j)=
      (e i*e j^2)*(actualDelta i k*e k):=by ring
  simp_rw [H,←Finset.mul_sum,actual_delta_sum]
  have H'(i j:Fin d):e i*e j^2*e i=e i^2*e j^2:=by ring
  simp_rw [H',←Finset.mul_sum,he,mul_one]
  exact he

lemma actual_rank_D3 {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualRank3 e) (actualD₃ e)=1:=by
  unfold actualTensorInner actualRank3 actualD₃
  have H(i j k:Fin d):e i*e j*e k*(actualDelta j k*e i)=
      (e i^2*e j)*(actualDelta j k*e k):=by ring
  simp_rw [H,←Finset.mul_sum,actual_delta_sum]
  have H'(i j:Fin d):e i^2*e j*e j=e i^2*e j^2:=by ring
  simp_rw [H',←Finset.mul_sum,he,mul_one]
  exact he

def actualDsum {d:ℕ} (e:Fin d→ℝ) (i j k:Fin d):ℝ:=
  actualD₁ e i j k+actualD₂ e i j k+actualD₃ e i j k

lemma actual_Dsum_norm {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualDsum e) (actualDsum e)=3*(d:ℝ)+6:=by
  unfold actualDsum
  simp only [actual_tensor_inner_add_left,actual_tensor_inner_add_right]
  rw [actual_D1_norm e he,actual_D2_norm e he,actual_D3_norm e he,
      actual_D1_D2 e he,actual_D1_D3 e he,actual_D2_D3 e he,
      actual_tensor_inner_symm (actualD₂ e) (actualD₁ e),
      actual_tensor_inner_symm (actualD₃ e) (actualD₁ e),
      actual_tensor_inner_symm (actualD₃ e) (actualD₂ e),
      actual_D1_D2 e he,actual_D1_D3 e he,actual_D2_D3 e he]
  ring

lemma actual_rank_Dsum {d:ℕ} (e:Fin d→ℝ) (he:∑ i,e i^2=1):
    actualTensorInner (actualRank3 e) (actualDsum e)=3:=by
  unfold actualDsum
  simp only [actual_tensor_inner_add_right,actual_rank_D1 e he,actual_rank_D2 e he,actual_rank_D3 e he]
  norm_num

/-- The actual degree-one Hessian density summed over all components.
This calculation works in every coordinate frame, not an assumed aligned point. -/
theorem actual_trial_hessian_sq_sum {d:ℕ} (ρ A P:ℝ→ℝ) (x:Fin d→ℝ) (hr:0<actualRadius x):
    ∑ i,∑ j,∑ k,(actualTrialHessian ρ A P x i j k)^2 =
      (P (actualRadius x))^2+3*((d:ℝ)-1)*(actualTrialQ ρ A x)^2 := by
  let e:=actualUnit x
  let q:=actualTrialQ ρ A x
  let p:=P (actualRadius x)
  have he:∑ i,e i^2=1:=actual_unit_radius_norm x hr
  let H:=actualTrialHessian ρ A P x
  have hH:H=(fun i j k=>(p+3*q)*actualRank3 e i j k+(-q)*actualDsum e i j k):=by
    funext i j k
    unfold H actualTrialHessian actualRank3 actualDsum actualD₁ actualD₂ actualD₃
    dsimp [e,q,p]
    ring
  have hnorm:(∑ i,∑ j,∑ k,(H i j k)^2)=actualTensorInner H H:=by
    unfold actualTensorInner;simp only [pow_two]
  change _=p^2+3*((d:ℝ)-1)*q^2
  rw [hnorm,hH,actual_tensor_inner_add_left]
  simp only [actual_tensor_inner_add_right,actual_tensor_inner_scale_left,actual_tensor_inner_scale_right]
  rw [actual_rank3_norm e he,actual_rank_Dsum e he,actual_tensor_inner_symm (actualDsum e) (actualRank3 e),
    actual_rank_Dsum e he,actual_Dsum_norm e he]
  ring

/-- Literal Laplacian of a component obtained by contracting its verified Hessian. -/
theorem actual_trial_laplacian {d:ℕ} (ρ A P:ℝ→ℝ) (x:Fin d→ℝ) (hr:0<actualRadius x) (i:Fin d):
    ∑ j,actualTrialHessian ρ A P x i j j=
      (P (actualRadius x)-((d:ℝ)-1)*actualTrialQ ρ A x)*actualUnit x i:=by
  let e:=actualUnit x
  let q:=actualTrialQ ρ A x
  let p:=P (actualRadius x)
  have he:∑ j,e j^2=1:=actual_unit_radius_norm x hr
  have H(j:Fin d):actualTrialHessian ρ A P x i j j=
      (p+3*q)*e i*e j^2-q*(2*(actualDelta i j*e j)+e i):=by
    unfold actualTrialHessian
    simp only [actualDelta,ite_true,one_mul]
    dsimp [e,q,p]
    ring
  change _=(p-((d:ℝ)-1)*q)*e i
  simp_rw [H,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    he,mul_one,actual_delta_sum]
  simp
  ring

/-- Actual squared gradient sum; delta and rank-one contributions are
contracted at the literal unit radial vector. -/
theorem actual_trial_gradient_sq_sum {d:ℕ} (ρ A:ℝ→ℝ) (x:Fin d→ℝ) (hr:0<actualRadius x):
    ∑ i,∑ j,(actualTrialGradient ρ A x i j)^2=
      (A (actualRadius x))^2+((d:ℝ)-1)*(ρ (actualRadius x)/actualRadius x)^2:=by
  let e:=actualUnit x
  let a:=A (actualRadius x)
  let b:=ρ (actualRadius x)/actualRadius x
  have he:∑ j,e j^2=1:=actual_unit_radius_norm x hr
  have H(i j:Fin d):(actualTrialGradient ρ A x i j)^2=
      b^2*actualDelta i j+2*b*(a-b)*(e i*(actualDelta i j*e j))+(a-b)^2*e i^2*e j^2:=by
    unfold actualTrialGradient
    dsimp [a,b,e]
    by_cases H:i=j
    · simp [actualDelta,H];ring
    · simp [actualDelta,H];ring
  change _=a^2+((d:ℝ)-1)*b^2
  have HI(i:Fin d):(∑ j,(actualTrialGradient ρ A x i j)^2)=
      b^2+(2*b*(a-b)+(a-b)^2)*e i^2:=by
    simp_rw [H,Finset.sum_add_distrib,←Finset.mul_sum,actual_delta_sum_one,actual_delta_sum,he,mul_one]
    ring
  simp_rw [HI,Finset.sum_add_distrib,←Finset.mul_sum,he,mul_one]
  simp
  ring

theorem actual_trial_mass_sq_sum {d:ℕ} (ρ:ℝ→ℝ) (x:Fin d→ℝ) (hr:0<actualRadius x):
    ∑ i,(actualRadialTrial ρ x i)^2=(ρ (actualRadius x))^2:=by
  unfold actualRadialTrial
  simp_rw [mul_pow,←Finset.mul_sum,actual_unit_radius_norm x hr,mul_one]

#print axioms actual_rank3_norm
#print axioms actual_Dsum_norm
#print axioms actual_trial_hessian_sq_sum
#print axioms actual_trial_laplacian
#print axioms actual_trial_gradient_sq_sum
#print axioms actual_trial_mass_sq_sum
end
end ChasmanFreePlate
