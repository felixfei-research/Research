import RubinsteinDukeKilledAttemptKernel
import Mathlib.Analysis.SpecialFunctions.Exponential

open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def rdKilledIter (n:ℕ)(d:ℝ)(m:ℕ)(f:RDOneMark n→ℝ):RDOneMark n→ℝ:=
  (rdKilledAttemptKernel n d)^[m] f

theorem rd_killed_iter_range (n:ℕ)(d:ℝ)(hd:0≤d)(m:ℕ)(f:RDOneMark n→ℝ){B:ℝ}
    (hB:0≤B)(hf:∀ p,-B≤f p ∧ f p≤B):
    ∀ p,-B≤rdKilledIter n d m f p ∧ rdKilledIter n d m f p≤B:=by
  induction m with
  | zero => simpa [rdKilledIter] using hf
  | succ m ih =>
    simp only [rdKilledIter,Function.iterate_succ_apply']
    exact rd_killed_kernel_range n d hd _ hB ih

theorem rd_killed_iter_positive (n:ℕ)(d:ℝ)(hd:0≤d)(m:ℕ)(f:RDOneMark n→ℝ)(hf:∀ p,0≤f p):
    ∀ p,0≤rdKilledIter n d m f p:=by
  induction m with
  | zero => simpa [rdKilledIter] using hf
  | succ m ih =>
    simp only [rdKilledIter,Function.iterate_succ_apply']
    exact rd_killed_kernel_positive n d hd _ ih

theorem rd_killed_iter_add (n:ℕ)(d:ℝ)(m:ℕ)(f g:RDOneMark n→ℝ):
    rdKilledIter n d m (f+g)=rdKilledIter n d m f+rdKilledIter n d m g:=by
  induction m with
  | zero => simp [rdKilledIter]
  | succ m ih =>
    simp only [rdKilledIter,Function.iterate_succ_apply'] at ih ⊢
    rw [ih,map_add]

theorem rd_killed_iter_smul (n:ℕ)(d:ℝ)(m:ℕ)(a:ℝ)(f:RDOneMark n→ℝ):
    rdKilledIter n d m (a • f)=a • rdKilledIter n d m f:=by
  induction m with
  | zero => simp [rdKilledIter]
  | succ m ih =>
    simp only [rdKilledIter,Function.iterate_succ_apply'] at ih ⊢
    rw [ih,map_smul]

/-- Actual killed finite-attempt chain mixed by normalized Poisson count
of parameter ct. This defines the finite one-time sub-Markov kernel, not
a continuous-time sample-path construction. -/
noncomputable def rdKilledPoisson (n:ℕ)(d t:ℝ)(f:RDOneMark n→ℝ)(p:RDOneMark n):ℝ:=
  ∑' m:ℕ,rdPoissonMass (((n:ℝ)+2*(2*d+1))*t) m*rdKilledIter n d m f p

theorem rd_killed_poisson_summable (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)
    (f:RDOneMark n→ℝ)(p:RDOneMark n):
    Summable (fun m:ℕ=>rdPoissonMass (((n:ℝ)+2*(2*d+1))*t) m*rdKilledIter n d m f p):=by
  let B:=∑ q:RDOneMark n,|f q|
  have hB:0≤B:=Finset.sum_nonneg (fun q _=>abs_nonneg _)
  have hfB:∀ q:RDOneMark n,-B≤f q ∧ f q≤B:=by
    intro q
    have H:|f q|≤B:=Finset.single_le_sum (fun i _=>abs_nonneg (f i)) (mem_univ q)
    exact abs_le.mp H
  let lam:=((n:ℝ)+2*(2*d+1))*t
  have hlam:0≤lam:=by dsimp [lam];positivity
  apply ((rdPoissonMass_summable lam).mul_right B).of_norm_bounded
  intro m
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rdPoissonMass_nonnegative lam hlam m)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (rd_killed_iter_range n d hd m f hB hfB p)) (rdPoissonMass_nonnegative lam hlam m)

theorem rd_killed_poisson_positive (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)
    (f:RDOneMark n→ℝ)(hf:∀ p,0≤f p):
    ∀ p,0≤rdKilledPoisson n d t f p:=by
  intro p
  unfold rdKilledPoisson
  apply tsum_nonneg
  intro m
  exact mul_nonneg (rdPoissonMass_nonnegative _ (by positivity) _) (rd_killed_iter_positive n d hd m f hf p)

theorem rd_killed_poisson_add (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)(f g:RDOneMark n→ℝ):
    rdKilledPoisson n d t (f+g)=rdKilledPoisson n d t f+rdKilledPoisson n d t g:=by
  funext p
  simp only [rdKilledPoisson,rd_killed_iter_add,Pi.add_apply]
  let lam:ℝ:=((n:ℝ)+2*(2*d+1))*t
  have E:∀ m:ℕ,rdPoissonMass lam m*(rdKilledIter n d m f p+rdKilledIter n d m g p)=rdPoissonMass lam m*rdKilledIter n d m f p+rdPoissonMass lam m*rdKilledIter n d m g p:=by intro m;ring
  change (∑' m:ℕ,rdPoissonMass lam m*(rdKilledIter n d m f p+rdKilledIter n d m g p))=_
  simp_rw [E]
  exact tsum_add (rd_killed_poisson_summable n d t hd ht f p) (rd_killed_poisson_summable n d t hd ht g p)

theorem rd_killed_poisson_smul (n:ℕ)(d t:ℝ)(a:ℝ)(f:RDOneMark n→ℝ):
    rdKilledPoisson n d t (a • f)=a • rdKilledPoisson n d t f:=by
  funext p
  simp only [rdKilledPoisson,rd_killed_iter_smul,Pi.smul_apply,smul_eq_mul]
  rw [←tsum_mul_left]
  apply tsum_congr
  intro m
  ring

theorem rd_killed_poisson_mono (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)(f g:RDOneMark n→ℝ)
    (h:∀ p,f p≤g p):∀ p,rdKilledPoisson n d t f p≤rdKilledPoisson n d t g p:=by
  have H:=rd_killed_poisson_positive n d t hd ht (g-f) (fun p=>sub_nonneg.mpr (h p))
  have E:(g-f)+f=g:=sub_add_cancel _ _
  have F:=rd_killed_poisson_add n d t hd ht (g-f) f
  rw [E] at F
  intro p
  have hp:=congrFun F p
  change rdKilledPoisson n d t g p=rdKilledPoisson n d t (g-f) p+rdKilledPoisson n d t f p at hp
  linarith [H p]

theorem rd_poisson_normalizer_exp (x:ℝ):rdPoissonNormalizer x=Real.exp x:=by
  unfold rdPoissonNormalizer rdPoissonTerm
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem rd_killed_iter_eigen (n:ℕ)(d b:ℝ)(m:ℕ)(v:RDOneMark n→ℝ)
    (hEig:∀ p,validMarkedGenerator n 1 d v p=-b*v p):
    rdKilledIter n d m v=(1-b/((n:ℝ)+2*(2*d+1)))^m • v:=by
  let c:ℝ:=(n:ℝ)+2*(2*d+1)
  have H:rdKilledAttemptKernel n d v=(1-b/c) • v:=by
    funext p
    change v p+c⁻¹*validMarkedGenerator n 1 d v p=(1-b/c)*v p
    rw [hEig p,div_eq_mul_inv]
    ring
  induction m with
  | zero => simp [rdKilledIter]
  | succ m ih =>
    simp only [rdKilledIter,Function.iterate_succ_apply'] at ih ⊢
    rw [ih,map_smul,H,smul_smul,pow_succ]

theorem rd_killed_poisson_eigen (n:ℕ)(d t b:ℝ)(hd:0≤d)(ht:0≤t)(v:RDOneMark n→ℝ)
    (hEig:∀ p,validMarkedGenerator n 1 d v p=-b*v p):
    rdKilledPoisson n d t v=Real.exp (-b*t) • v:=by
  let c:ℝ:=(n:ℝ)+2*(2*d+1)
  have hc:0<c:=by dsimp [c];positivity
  funext p
  simp only [rdKilledPoisson,rd_killed_iter_eigen n d b _ v hEig,Pi.smul_apply,smul_eq_mul]
  change (∑' m:ℕ,rdPoissonMass (c*t) m*((1-b/c)^m*v p))=Real.exp (-b*t)*v p
  have E:∀ m:ℕ,rdPoissonMass (c*t) m*((1-b/c)^m*v p)=
      (rdPoissonTerm ((c-b)*t) m/rdPoissonNormalizer (c*t))*v p:=by
    intro m
    unfold rdPoissonMass rdPoissonTerm
    have hc1:c*t*(1-b/c)=(c-b)*t:=by field_simp [hc.ne'] <;> ring
    calc
      _=((c*t)^m*(1-b/c)^m)/(m.factorial:ℝ)/rdPoissonNormalizer (c*t)*v p:=by ring
      _=_:=by rw [←mul_pow,hc1]
  simp_rw [E]
  rw [tsum_mul_right,tsum_div_const]
  change rdPoissonNormalizer ((c-b)*t)/rdPoissonNormalizer (c*t)*v p=_
  rw [rd_poisson_normalizer_exp,rd_poisson_normalizer_exp,←Real.exp_sub]
  congr 1
  ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_killed_iter_range
#print axioms RubinsteinDuke.rd_killed_iter_positive
#print axioms RubinsteinDuke.rd_killed_poisson_summable
#print axioms RubinsteinDuke.rd_killed_poisson_positive
#print axioms RubinsteinDuke.rd_killed_poisson_add
#print axioms RubinsteinDuke.rd_killed_poisson_smul
#print axioms RubinsteinDuke.rd_killed_poisson_mono
#print axioms RubinsteinDuke.rd_poisson_normalizer_exp
#print axioms RubinsteinDuke.rd_killed_iter_eigen
#print axioms RubinsteinDuke.rd_killed_poisson_eigen
