import RubinsteinDukeKilledPoissonSemigroup

open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def rdOneMarkSurvival (n:ℕ)(d t:ℝ)(p:RDOneMark n):ℝ:=
  rdKilledPoisson n d t (fun _=>1) p

theorem rd_one_mark_survival_bounds (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)(p:RDOneMark n):
    0≤rdOneMarkSurvival n d t p ∧ rdOneMarkSurvival n d t p≤1:=by
  refine ⟨rd_killed_poisson_positive n d t hd ht _ (fun _=>zero_le_one) p,?_⟩
  let lam:=((n:ℝ)+2*(2*d+1))*t
  have hL:0≤lam:=by dsimp [lam];positivity
  have H:∀ m:ℕ,rdKilledIter n d m (fun _=>1) p≤1:=
    fun m=>(rd_killed_iter_range n d hd m _ zero_le_one (fun _=>⟨by norm_num,le_rfl⟩) p).2
  change (∑' m:ℕ,rdPoissonMass lam m*rdKilledIter n d m (fun _=>1) p)≤1
  calc
    _≤∑' m:ℕ,rdPoissonMass lam m:=tsum_le_tsum (fun m=>mul_le_of_le_one_right (rdPoissonMass_nonnegative lam hL m) (H m))
      (rd_killed_poisson_summable n d t hd ht _ p) (rdPoissonMass_summable lam)
    _=1:=rdPoissonMass_total lam hL

/-- Actual paper Eq. (7): at least one physical initial marked state
has survival probability at least exp(-b*t) for the attained eigenvalue b.
No Perron positivity or irreducibility assumption: compare an eigenvector
of maximal absolute value with the constant test. -/
theorem rd_one_mark_worst_survival_ge_eigen (n:ℕ)(d t b:ℝ)(hd:0≤d)(ht:0≤t)
    (hEig:ValidMarkedEigenvalue n 1 d b):
    ∃ p:RDOneMark n,Real.exp (-b*t)≤rdOneMarkSurvival n d t p:=by
  obtain ⟨v,hv,he⟩:=hEig
  have hN:(Finset.univ:Finset (RDOneMark n)).Nonempty:=⟨leftMarked n,mem_univ _⟩
  obtain ⟨p,hp,hMax⟩:=Finset.exists_max_image Finset.univ (fun q:RDOneMark n=>|v q|) hN
  let B:=|v p|
  have hB:0<B:=by
    obtain ⟨q,hq⟩:∃ q:RDOneMark n,v q≠0:=by by_contra! h;exact hv (funext h)
    exact (abs_pos.mpr hq).trans_le (hMax q (mem_univ _))
  have hBound:∀ q:RDOneMark n,-B≤v q ∧ v q≤B:=fun q=>abs_le.mp (hMax q (mem_univ _))
  let one:RDOneMark n→ℝ:=fun _=>1
  have Hlo:=rd_killed_poisson_mono n d t hd ht ((-B) • one) v (fun q=>by simpa [one] using (hBound q).1) p
  have Hhi:=rd_killed_poisson_mono n d t hd ht v (B • one) (fun q=>by simpa [one] using (hBound q).2) p
  rw [rd_killed_poisson_smul,rd_killed_poisson_eigen n d t b hd ht v he] at Hlo
  rw [rd_killed_poisson_smul,rd_killed_poisson_eigen n d t b hd ht v he] at Hhi
  change (-B)*rdOneMarkSurvival n d t p≤Real.exp (-b*t)*v p at Hlo
  change Real.exp (-b*t)*v p≤B*rdOneMarkSurvival n d t p at Hhi
  have heAbs:|Real.exp (-b*t)*v p|≤B*rdOneMarkSurvival n d t p:=abs_le.mpr ⟨by linarith only [Hlo],Hhi⟩
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at heAbs
  exact ⟨p,le_of_mul_le_mul_right (show Real.exp (-b*t)*B≤rdOneMarkSurvival n d t p*B by linarith only [heAbs]) hB⟩

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_one_mark_survival_bounds
#print axioms RubinsteinDuke.rd_one_mark_worst_survival_ge_eigen
