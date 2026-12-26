import LondonActualFiniteFormLedger
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {I:Type*} [Fintype I]
variable {P:Type*} [Fintype P] [DecidableEq P]

def londonGroupComponent (φ:S→E→ℝ)(ψ:P→E→E→ℝ)(a b:P→S):Option P→(S→E)→ℝ:=
  fun k=>k.elim (londonGroundProduct φ) (fun p=>londonPairOrbitalProduct φ (ψ p) (a p) (b p))

lemma london_one_body_density_symm (b:I→E)(F H:(S→E)→ℝ):
    londonOneBodyBilinearDensity b F H=londonOneBodyBilinearDensity b H F:=by
  funext x
  unfold londonOneBodyBilinearDensity
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · apply Finset.sum_congr rfl
    intro j _; ring
  · ring

/-- Physical one-body part of the exact normalized correlated group
trial, relative to the actual normalized ground baseline. Distinct
pairs are orthogonal in the actual form, each diagonal pair factors
its real two-site energy plus spectator energies, and the literal
normalization subtracts the baseline of precisely the two replaced
site orbitals. A.e. differentiability and explicitly integrable
bilinear densities are the named regularity hypotheses. -/
theorem actual_london_correlated_one_body_form_ledger (b:I→E)
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (he:∀i x,φ i (-x)=φ i x)
    (hAtom:∀i,Integrable (londonAtomicFormDensity b (φ i)) μ)
    (ψ:P→E→E→ℝ)(hψ:∀p,MemLp (fun z:E×E=>ψ p z.1 z.2) 2 (μ.prod μ))
    (hL:∀p x z,ψ p (-x) z= -ψ p x z)(hRt:∀p x z,ψ p x (-z)= -ψ p x z)
    (hLeft:∀p,Integrable (fun z:E×E=>londonPairLeftDensity b (ψ p) z.1 z.2) (μ.prod μ))
    (hRight:∀p,Integrable (fun z:E×E=>londonPairRightDensity b (ψ p) z.1 z.2) (μ.prod μ))
    (a d:P→S)(hpair:∀p,a p≠d p)(hDistinct:∀p q,p≠q→({a p,d p}:Finset S)≠{a q,d q})
    (r:S→S→ℝ)
    (hDiff:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀(p:Option P) i j,DifferentiableAt ℝ
       (fun t:ℝ=>londonGroupComponent φ ψ a d p (londonSiteLine x i (b j) t)) 0)
    (hInt:∀p q:Option P,Integrable (londonOneBodyBilinearDensity b (londonGroupComponent φ ψ a d p) (londonGroupComponent φ ψ a d q))
        (Measure.pi (fun _:S=>μ))):
    let B:=londonGroupPairBudget μ ψ a d r
    let N:=fun p:P=>∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ
    let E0:=fun i:S=>londonAtomicForm μ b (φ i)
    Integrable (londonOneBodyBilinearDensity b (londonCorrelatedGroupTrial μ φ ψ a d r) (londonCorrelatedGroupTrial μ φ ψ a d r)) (Measure.pi (fun _:S=>μ)) ∧
    londonOneBodyForm μ b (londonCorrelatedGroupTrial μ φ ψ a d r)-(∑i,E0 i)=
      (∑p,((r (a p) (d p))^6)⁻¹*(londonPairAtomicForm μ b (ψ p)-N p*(E0 (a p)+E0 (d p))))/(1+B):=by
  intro B N E0
  let F:=londonGroupComponent φ ψ a d
  let c:=fun p:Option P=>p.elim (1:ℝ) (fun p=>-((r (a p) (d p))^3)⁻¹)
  let W:=fun x:S→E=>∑p,c p*F p x
  have hOrth:∀p q:Option P,p≠q→(∫x:S→E,londonOneBodyBilinearDensity b (F p) (F q) x ∂Measure.pi (fun _:S=>μ))=0:=by
    intro p q hpq
    cases p using Option.rec with
    | none =>
      cases q using Option.rec with
      | none => exact (hpq rfl).elim
      | some q =>
        exact actual_london_ground_pair_one_body_form_orthogonal μ b φ he (ψ q) (hL q) (hRt q) (a q) (d q) (hpair q)
    | some p =>
      cases q using Option.rec with
      | none =>
        rw [london_one_body_density_symm]
        exact actual_london_ground_pair_one_body_form_orthogonal μ b φ he (ψ p) (hL p) (hRt p) (a p) (d p) (hpair p)
      | some q =>
        have hne:p≠q:=fun H=>hpq (congrArg some H)
        exact actual_london_distinct_pair_one_body_form_orthogonal μ b φ he (ψ p) (ψ q) (hL p) (hRt p) (hL q) (hRt q)
          (a p) (d p) (a q) (d q) (hpair p) (hpair q) (hDistinct p q hne)
  have hF:=actual_london_finite_orthogonal_one_body_form μ b F c hDiff hInt hOrth
  have hW:W=(fun x:S→E=>londonGroundProduct φ x-londonPairExcitation φ ψ a d r x):=by
    funext x
    unfold W
    rw [Fintype.sum_option]
    simp [F,c,londonGroupComponent,londonPairExcitation,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hE:∀p:P,londonOneBodyForm μ b (F (some p))=londonPairAtomicForm μ b (ψ p)+N p*((∑k,E0 k)-E0 (a p)-E0 (d p)):=by
    intro p
    have H:=(actual_london_pair_group_diagonal_form μ b φ hφ hNorm hAtom (ψ p) (hψ p) (hLeft p) (hRight p) (a p) (d p) (hpair p)).2
    change londonOneBodyForm μ b (F (some p))=londonPairAtomicForm μ b (ψ p)+N p*(∑k∈(Finset.univ.erase (a p)).erase (d p),E0 k) at H
    rw [H]
    have h1:=Finset.sum_erase_add Finset.univ E0 (Finset.mem_univ (a p))
    have h2:=Finset.sum_erase_add (Finset.univ.erase (a p)) E0 (show d p∈Finset.univ.erase (a p) from by simp [(hpair p).symm])
    have hEq:(∑k∈(Finset.univ.erase (a p)).erase (d p),E0 k)=(∑k,E0 k)-E0 (a p)-E0 (d p):=by linarith only [h1,h2]
    rw [hEq]
  have hE0:londonOneBodyForm μ b (F none)=∑k,E0 k:=(actual_london_ground_group_diagonal_form μ b φ hφ hNorm hAtom).2
  have hB:0≤B:=by
    unfold B londonGroupPairBudget
    exact Finset.sum_nonneg (fun p _=>mul_nonneg (by positivity) (integral_nonneg (fun _=>sq_nonneg _)))
  have hBp:0<1+B:=by linarith
  have hTrial:londonCorrelatedGroupTrial μ φ ψ a d r=fun x:S→E=>(Real.sqrt (1+B))⁻¹*W x:=by
    funext x; unfold londonCorrelatedGroupTrial; rw [hW,div_eq_inv_mul]
  rw [hTrial]
  refine ⟨?_,?_⟩
  · rw [london_one_body_scaling]; exact hF.1.const_mul _
  · rw [london_one_body_form_scaling,hF.2,Fintype.sum_option,hE0]
    simp_rw [hE]
    have hc:∀p:P,(c (some p))^2=((r (a p) (d p))^6)⁻¹:=by
      intro p
      unfold c
      simp only [Option.elim_some,neg_sq,inv_pow,←pow_mul]
    rw [show (c none)^2=1 by norm_num [c],one_mul]
    simp_rw [hc]
    rw [inv_pow,Real.sq_sqrt hBp.le]
    let w:=fun p=>((r (a p) (d p))^6)⁻¹
    let A:=∑k,E0 k
    let U:=fun p=>londonPairAtomicForm μ b (ψ p)-N p*(E0 (a p)+E0 (d p))
    change (1+B)⁻¹*(A+∑p,w p*(londonPairAtomicForm μ b (ψ p)+N p*(A-E0 (a p)-E0 (d p))))-A=
       (∑p,w p*U p)/(1+B)
    have hs: (∑p,w p*(londonPairAtomicForm μ b (ψ p)+N p*(A-E0 (a p)-E0 (d p))))=
       (∑p,w p*U p)+B*A:=by
      unfold B londonGroupPairBudget
      rw [Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      change w p*(londonPairAtomicForm μ b (ψ p)+N p*(A-E0 (a p)-E0 (d p)))=w p*U p+w p*N p*A
      unfold U
      ring
    rw [hs]
    field_simp [hBp.ne']
    <;> ring

#print axioms actual_london_correlated_one_body_form_ledger
end
end LondonLower
