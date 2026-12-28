import RubinsteinDukeOccupancyMixing
import RubinsteinDukeAttainedGap

open Finset
open scoped BigOperators
namespace RubinsteinDuke

abbrev RDOneMark (n:ℕ):=ValidMarks (Fin (n+1)) 1

noncomputable def rdMarkedBirth {n:ℕ}(i:Fin (n+1))(f:RDOneMark n→ℝ)(p:RDOneMark n):ℝ:=
  if i∈p.val.1 then f p else f (endMarkEquiv i p)

noncomputable def rdMarkedDeath {n:ℕ}(i:Fin (n+1))(f:RDOneMark n→ℝ)(p:RDOneMark n):ℝ:=
  if i∈p.val.2 then 0 else if i∈p.val.1 then f (endMarkEquiv i p) else f p

/-- The actual one-mark killed test value after each native attempted
event: vacancy exchanges, births at the two ends, and deaths with
zero value when the unique mark is deleted. -/
noncomputable def rdMarkedAttemptValue {n:ℕ}(f:RDOneMark n→ℝ)(p:RDOneMark n):RDAttempt n→ℝ
  | Sum.inl i=>if activeEdge i.castSucc i.succ p.val.1 then f (edgeMarkEquiv i.castSucc i.succ p) else f p
  | Sum.inr j=>if j=0 then rdMarkedBirth 0 f p else if j=1 then rdMarkedDeath 0 f p else
      if j=2 then rdMarkedBirth (Fin.last n) f p else rdMarkedDeath (Fin.last n) f p

theorem rd_marked_boundary_generator {n:ℕ}(d:ℝ)(i:Fin (n+1))(f:RDOneMark n→ℝ)(p:RDOneMark n):
    2*d*(rdMarkedBirth i f p-f p)+(rdMarkedDeath i f p-f p)=
      markedEnd d i (extendValid f) p.val.1 p.val.2:=by
  rw [actual_end_on_valid]
  by_cases hj:i∈p.val.2
  · have hs:=p.property.1 hj
    simp [rdMarkedBirth,rdMarkedDeath,hs,hj,jumpTerm,endRate,endKill]
  · by_cases hs:i∈p.val.1
    · simp [rdMarkedBirth,rdMarkedDeath,hs,hj,jumpTerm,endRate,endKill]
    · simp [rdMarkedBirth,rdMarkedDeath,hs,hj,jumpTerm,endRate,endKill]

theorem rd_marked_attempt_generator_is_actual (n:ℕ)(d:ℝ)(f:RDOneMark n→ℝ)(p:RDOneMark n):
    (∑ a:RDAttempt n,rdAttemptRate d a*(rdMarkedAttemptValue f p a-f p))=
      validMarkedGenerator n 1 d f p:=by
  change _=markedKilledGenerator n d (extendValid f) p.val.1 p.val.2
  rw [Fintype.sum_sum_type]
  simp only [rdAttemptRate,rdMarkedAttemptValue,one_mul,markedKilledGenerator]
  have hBulk:∀ i:Fin n, (if activeEdge i.castSucc i.succ p.val.1 then f (edgeMarkEquiv i.castSucc i.succ p) else f p)-f p=
      markedEdge i.castSucc i.succ (extendValid f) p.val.1 p.val.2:=by
    intro i
    rw [actual_edge_on_valid]
    by_cases he:activeEdge i.castSucc i.succ p.val.1 <;> simp [he,jumpTerm,edgeRate]
  simp_rw [hBulk]
  simp [Fin.sum_univ_succ]
  linarith only [rd_marked_boundary_generator d (0:Fin (n+1)) f p,rd_marked_boundary_generator d (Fin.last n) f p]

/-- The rate-normalized killed attempt transition is exactly I+L/c,
where c is the total rate of the physical attempted events. -/
noncomputable def rdKilledAttemptKernel (n:ℕ)(d:ℝ):(RDOneMark n→ℝ)→ₗ[ℝ](RDOneMark n→ℝ):=
  LinearMap.id+(( (n:ℝ)+2*(2*d+1))⁻¹) • validMarkedGenerator n 1 d

theorem rd_killed_kernel_eq_attempt_average (n:ℕ)(d:ℝ)(hd:0≤d)(f:RDOneMark n→ℝ)(p:RDOneMark n):
    rdKilledAttemptKernel n d f p=
      (∑ a:RDAttempt n,rdAttemptRate d a*rdMarkedAttemptValue f p a)/((n:ℝ)+2*(2*d+1)):=by
  let c:ℝ:=(n:ℝ)+2*(2*d+1)
  have hc:0<c:=by dsimp [c];positivity
  have H:=rd_marked_attempt_generator_is_actual n d f p
  simp_rw [mul_sub] at H
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,rdAttemptRate_total] at H
  change f p+c⁻¹*validMarkedGenerator n 1 d f p=(∑ a:RDAttempt n,rdAttemptRate d a*rdMarkedAttemptValue f p a)/c
  change (∑ a:RDAttempt n,rdAttemptRate d a*rdMarkedAttemptValue f p a)-c*f p=validMarkedGenerator n 1 d f p at H
  rw [←H]
  field_simp [hc.ne']
  <;> ring

theorem rd_marked_attempt_range {n:ℕ}(f:RDOneMark n→ℝ)(p:RDOneMark n)(a:RDAttempt n)
    {B:ℝ}(hB:0≤B)(hf:∀ q,-B≤f q ∧ f q≤B):
    -B≤rdMarkedAttemptValue f p a ∧ rdMarkedAttemptValue f p a≤B:=by
  cases a with
  | inl i =>
    simp only [rdMarkedAttemptValue]
    split_ifs <;> exact hf _
  | inr j =>
    simp only [rdMarkedAttemptValue]
    split_ifs <;> simp only [rdMarkedBirth,rdMarkedDeath] <;>
      split_ifs <;> first | exact hf _ | exact ⟨by linarith,hB⟩

theorem rd_marked_attempt_nonnegative {n:ℕ}(f:RDOneMark n→ℝ)(p:RDOneMark n)(a:RDAttempt n)
    (hf:∀ q,0≤f q):0≤rdMarkedAttemptValue f p a:=by
  cases a with
  | inl i =>
    simp only [rdMarkedAttemptValue]
    split_ifs <;> exact hf _
  | inr j =>
    simp only [rdMarkedAttemptValue]
    split_ifs <;> simp only [rdMarkedBirth,rdMarkedDeath] <;>
      split_ifs <;> first | exact hf _ | exact le_rfl

theorem rd_killed_kernel_positive (n:ℕ)(d:ℝ)(hd:0≤d)(f:RDOneMark n→ℝ)(hf:∀ p,0≤f p):
    ∀ p,0≤rdKilledAttemptKernel n d f p:=by
  intro p
  rw [rd_killed_kernel_eq_attempt_average n d hd]
  exact div_nonneg (Finset.sum_nonneg (fun a _=>mul_nonneg (rdAttemptRate_nonneg d hd a) (rd_marked_attempt_nonnegative f p a hf))) (by positivity)

theorem rd_killed_kernel_range (n:ℕ)(d:ℝ)(hd:0≤d)(f:RDOneMark n→ℝ){B:ℝ}
    (hB:0≤B)(hf:∀ p,-B≤f p ∧ f p≤B):
    ∀ p,-B≤rdKilledAttemptKernel n d f p ∧ rdKilledAttemptKernel n d f p≤B:=by
  intro p
  let c:ℝ:=(n:ℝ)+2*(2*d+1)
  have hc:0<c:=by dsimp [c];positivity
  rw [rd_killed_kernel_eq_attempt_average n d hd]
  constructor
  · apply (le_div_iff₀ hc).mpr
    calc
      _=∑ a:RDAttempt n,rdAttemptRate d a*(-B):=by rw [←Finset.sum_mul,rdAttemptRate_total];dsimp [c];ring
      _≤_:=Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (rd_marked_attempt_range f p a hB hf).1 (rdAttemptRate_nonneg d hd a))
  · apply (div_le_iff₀ hc).mpr
    calc
      _≤∑ a:RDAttempt n,rdAttemptRate d a*B:=Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (rd_marked_attempt_range f p a hB hf).2 (rdAttemptRate_nonneg d hd a))
      _=_:=by rw [←Finset.sum_mul,rdAttemptRate_total];dsimp [c];ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_marked_boundary_generator
#print axioms RubinsteinDuke.rd_marked_attempt_generator_is_actual
#print axioms RubinsteinDuke.rd_killed_kernel_eq_attempt_average
#print axioms RubinsteinDuke.rd_killed_kernel_positive
#print axioms RubinsteinDuke.rd_killed_kernel_range
