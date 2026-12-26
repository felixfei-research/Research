import LondonActualPhysicalCoordinateCompression
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (J:S→Type*) [∀s,Fintype (J s)] [∀s,DecidableEq (J s)]

def londonTensorMask (s:S)(m:J s→ℝ):EuclideanSpace ℝ ((s:S)→J s)→ₗ[ℝ]EuclideanSpace ℝ ((s:S)→J s) where
  toFun v:=WithLp.toLp 2 (fun c=>m (c s)*v c)
  map_add':=by
    intro u v
    apply PiLp.ext;intro c
    change m (c s)*(u c+v c)=m (c s)*u c+m (c s)*v c
    ring
  map_smul':=by
    intro t v
    apply PiLp.ext;intro c
    change m (c s)*(t*v c)=t*(m (c s)*v c)
    ring

lemma london_tensor_mask_apply (s:S)(m:J s→ℝ)(v:EuclideanSpace ℝ ((s:S)→J s))(c:(s:S)→J s):
    londonTensorMask J s m v c=m (c s)*v c:=rfl

lemma london_tensor_mask_norm (s:S)(m:J s→ℝ)(hm:∀i,|m i|≤1)(v:EuclideanSpace ℝ ((s:S)→J s)):
    ‖londonTensorMask J s m v‖≤‖v‖:=by
  have H:‖londonTensorMask J s m v‖^2≤‖v‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs,london_tensor_mask_apply,mul_pow]
    apply Finset.sum_le_sum;intro c _
    have H:=pow_le_pow_left₀ (abs_nonneg _) (hm (c s)) 2
    rw [sq_abs,one_pow] at H
    exact (mul_le_mul_of_nonneg_right H (sq_nonneg (v c))).trans_eq (one_mul _)
  nlinarith only [H,norm_nonneg (londonTensorMask J s m v),norm_nonneg v]

lemma london_tensor_masked_site_operator (s:S)(m n:J s→ℝ)(A:J s→J s→ℝ)(v:EuclideanSpace ℝ ((s:S)→J s)):
    londonTensorMask J s m (londonFiniteTensorSiteOperator J s A (londonTensorMask J s n v))=
      londonFiniteTensorSiteOperator J s (fun i j=>m i*A i j*n j) v:=by
  apply PiLp.ext;intro c
  simp only [london_tensor_mask_apply,london_finite_tensor_site_operator_apply,Function.update_self,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  ring

variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

def londonVacMask {α:Type*}[DecidableEq α](i:Option α):ℝ:=if i=none then 1 else 0

def londonExcMask {α:Type*}[DecidableEq α](i:Option α):ℝ:=if i=none then 0 else 1

def londonTensorVacuum (s:S):EuclideanSpace ℝ ((s:S)→Option (I s))→ₗ[ℝ]EuclideanSpace ℝ ((s:S)→Option (I s)):=
  londonTensorMask (fun s=>Option (I s)) s londonVacMask

def londonTensorExcited (s:S):EuclideanSpace ℝ ((s:S)→Option (I s))→ₗ[ℝ]EuclideanSpace ℝ ((s:S)→Option (I s)):=
  londonTensorMask (fun s=>Option (I s)) s londonExcMask

/-- Actual finite tensor compressions of the one-site coordinate matrices
satisfy every nonpair-block condition, including genuine independent
site commutation, norm contraction and the vacuum parity cancellation. -/
theorem actual_london_finite_tensor_dipole_blocks
    (ell:S→ℝ)(hEll:∀s,0≤ell s)
    (D:(a:S×Fin 3)→Option (I a.1)→Option (I a.1)→ℝ)
    (hD:∀a i j,D a i j=D a j i)
    (hD0:∀a,D a none none=0)
    (hNorm:∀a (f:Option (I a.1)→ℝ),
      (∑i:Option (I a.1),(∑j:Option (I a.1),D a i j*f j)^2)≤ell a.1^2*∑i:Option (I a.1),(f i)^2):
    LondonNeutralPhysicalBlocks ell (londonTensorVacuum I) (londonTensorExcited I)
      (fun a=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (D a)):=by
  let J:=fun s=>Option (I s)
  let P:=londonTensorVacuum I
  let Q:=londonTensorExcited I
  let X:=fun a:S×Fin 3=>londonFiniteTensorSiteOperator J a.1 (D a)
  let B:=fun (a:S×Fin 3) i j=>londonVacMask i*D a i j*londonExcMask j
  let Bd:=fun (a:S×Fin 3) i j=>londonExcMask i*D a i j*londonVacMask j
  let C:=fun (a:S×Fin 3) i j=>londonExcMask i*D a i j*londonExcMask j
  have hb(a:S×Fin 3)(v:EuclideanSpace ℝ ((s:S)→J s)):
      londonLowerBlock (P a.1) (Q a.1) (X a) v=londonFiniteTensorSiteOperator J a.1 (B a) v:=
    london_tensor_masked_site_operator J a.1 londonVacMask londonExcMask (D a) v
  have hbd(a:S×Fin 3)(v:EuclideanSpace ℝ ((s:S)→J s)):
      londonRaiseBlock (P a.1) (Q a.1) (X a) v=londonFiniteTensorSiteOperator J a.1 (Bd a) v:=
    london_tensor_masked_site_operator J a.1 londonExcMask londonVacMask (D a) v
  have hc(a:S×Fin 3)(v:EuclideanSpace ℝ ((s:S)→J s)):
      londonExcitedBlock (Q a.1) (X a) v=londonFiniteTensorSiteOperator J a.1 (C a) v:=
    london_tensor_masked_site_operator J a.1 londonExcMask londonExcMask (D a) v
  change LondonNeutralPhysicalBlocks ell P Q X
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s v
    exact london_tensor_mask_norm J s londonVacMask (fun i=>by unfold londonVacMask;split <;> norm_num) v
  · intro s v
    exact london_tensor_mask_norm J s londonExcMask (fun i=>by unfold londonExcMask;split <;> norm_num) v
  · intro a v
    exact actual_london_finite_tensor_site_norm J a.1 (D a) (hEll _) (hNorm a) v
  · intro s v
    apply PiLp.ext;intro c
    change londonVacMask (c s)*v c+londonExcMask (c s)*v c=v c
    unfold londonVacMask londonExcMask
    split <;> simp
  · intro a v
    have H:=london_tensor_masked_site_operator J a.1 londonVacMask londonVacMask (D a) v
    change P a.1 (X a (P a.1 v))=_ at H
    rw [H]
    apply PiLp.ext;intro c
    rw [london_finite_tensor_site_operator_apply]
    change (∑i:Option (I a.1),londonVacMask (c a.1)*D a (c a.1) i*londonVacMask i*v (Function.update c a.1 i))=0
    apply Finset.sum_eq_zero;intro i _
    unfold londonVacMask
    by_cases H₁:c a.1=none <;> by_cases H₂:i=none <;> simp [H₁,H₂,hD0]
  · intro a u v
    rw [hbd,hb,actual_london_finite_tensor_site_adjoint]
    have H:(fun i j=>Bd a j i)=B a:=by
      funext i j
      unfold B Bd
      rw [hD a j i]
      ring
    rw [H]
  · intro a u v
    rw [hc,hc,actual_london_finite_tensor_site_adjoint]
    have H:(fun i j=>C a j i)=C a:=by
      funext i j
      unfold C
      rw [hD a j i]
      ring
    rw [H]
  · intro a b h v
    rw [hb,hbd,hbd,hb]
    exact actual_london_finite_tensor_site_commute J a.1 b.1 h (B a) (Bd b) v
  · intro a b h v
    rw [hb,hc,hc,hb]
    exact actual_london_finite_tensor_site_commute J a.1 b.1 h (B a) (C b) v
  · intro a b h v
    rw [hc,hbd,hbd,hc]
    exact actual_london_finite_tensor_site_commute J a.1 b.1 h (C a) (Bd b) v

#print axioms actual_london_finite_tensor_dipole_blocks
end
end LondonLower
