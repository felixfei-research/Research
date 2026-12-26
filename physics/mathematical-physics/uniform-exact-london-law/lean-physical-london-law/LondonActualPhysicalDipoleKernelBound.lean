import LondonActualFiniteNeutralPhysicalLower
import LondonActualPairTensorShiftedForm
import LondonActualNeutralPhysicalDipoleMain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

def londonModeDipolePull (home:ι→S)(d:ι→Fin 3→ℝ)(p:ι→ℝ)(u:S×Fin 3):ℝ:=
  ∑i∈Finset.univ.filter (fun i=>home i=u.1),p i*d i u.2

def londonModeDipoleKernel (home:ι→S)(T:S×Fin 3→S×Fin 3→ℝ)(d:ι→Fin 3→ℝ)(i j:ι):ℝ:=
  ∑k:Fin 3,∑l:Fin 3,d i k*T (home i,k) (home j,l)*d j l

lemma london_mode_dipole_pullback (home:ι→S)(T:S×Fin 3→S×Fin 3→ℝ)(d:ι→Fin 3→ℝ)(p q:ι→ℝ):
    tensorPair (londonModeDipoleKernel home T d) p q =
      tensorPair T (londonModeDipolePull home d p) (londonModeDipolePull home d q):=by
  unfold tensorPair londonModeDipoleKernel londonModeDipolePull
  simp_rw [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  have H(s:S)(k:Fin 3):
      (∑t:S,∑l:Fin 3,∑i∈Finset.univ.filter (fun i=>home i=s),
          ∑j∈Finset.univ.filter (fun j=>home j=t),p i*d i k*T (s,k) (t,l)*(q j*d j l))=
      ∑i∈Finset.univ.filter (fun i=>home i=s),∑j:ι,∑l:Fin 3,p i*d i k*T (s,k) (home j,l)*(q j*d j l):=by
    calc
      _=∑t:S,∑i∈Finset.univ.filter (fun i=>home i=s),∑l:Fin 3,∑j∈Finset.univ.filter (fun j=>home j=t),p i*d i k*T (s,k) (t,l)*(q j*d j l):=by
        apply Finset.sum_congr rfl;intro t _
        rw [Finset.sum_comm]
      _=∑i∈Finset.univ.filter (fun i=>home i=s),∑t:S,∑l:Fin 3,∑j∈Finset.univ.filter (fun j=>home j=t),p i*d i k*T (s,k) (t,l)*(q j*d j l):=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl;intro i _
        calc
          _=∑t:S,∑j∈Finset.univ.filter (fun j=>home j=t),∑l:Fin 3,p i*d i k*T (s,k) (home j,l)*(q j*d j l):=by
            apply Finset.sum_congr rfl;intro t _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl;intro j hj
            rw [(Finset.mem_filter.mp hj).2]
          _=_:=Finset.sum_fiberwise _ home _
  -- regroup via exact fibre sums
  have H2(s:S)(k:Fin 3):
      (∑t:S,∑l:Fin 3,∑i∈Finset.univ.filter (fun i=>home i=s),
          ∑j∈Finset.univ.filter (fun j=>home j=t),p i*d i k*T (s,k) (t,l)*(q j*d j l))=
      ∑i∈Finset.univ.filter (fun i=>home i=s),∑j:ι,∑l:Fin 3,p i*d i k*T (s,k) (home j,l)*(q j*d j l):=H s k
  -- arrange RHS expanded sums
  symm
  calc
    _=∑s:S,∑k:Fin 3,∑t:S,∑l:Fin 3,∑i∈Finset.univ.filter (fun i=>home i=s),
          ∑j∈Finset.univ.filter (fun j=>home j=t),p i*d i k*T (s,k) (t,l)*(q j*d j l):=by
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    _=∑s:S,∑k:Fin 3,∑i∈Finset.univ.filter (fun i=>home i=s),∑j:ι,∑l:Fin 3,p i*d i k*T (s,k) (home j,l)*(q j*d j l):=by simp_rw [H2]
    _=∑i:ι,∑k:Fin 3,∑j:ι,∑l:Fin 3,p i*d i k*T (home i,k) (home j,l)*(q j*d j l):=by
      have K(s:S): (∑k:Fin 3,∑i∈Finset.univ.filter (fun i=>home i=s),∑j:ι,∑l:Fin 3,p i*d i k*T (s,k) (home j,l)*(q j*d j l))=
        ∑i∈Finset.univ.filter (fun i=>home i=s),∑k:Fin 3,∑j:ι,∑l:Fin 3,p i*d i k*T (home i,k) (home j,l)*(q j*d j l):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      simp_rw [K]
      exact Finset.sum_fiberwise _ home _
    _=_:=by
      apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro j _
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl;intro k _
      apply Finset.sum_congr rfl;intro l _
      ring

/-- Actual finite physical dipole matrix furnished by bounded coordinate
multiplication on local normalized orbitals. No dimension-dependent
absolute row sums enter the norm estimate. -/
theorem actual_london_physical_mode_dipole_pull_bound (home:ι→S)
    (u:S→Option ι→Lp ℝ 2 μ)(hOrtho:∀s t z,⟪u s t,u s z⟫_ℝ=if t=z then 1 else 0)
    (χ:S×Fin 3→E→ℝ)(hχ:∀a,Measurable (χ a))(ell:S→ℝ)(hEll:∀s,0≤ell s)
    (hB:∀a x,|χ a x|≤ell a.1)(w:S→ℝ)(hw:∀s,0≤w s){σ:ℝ}(hσ:∀s,w s*(ell s)^2≤σ)
    (p:ι→ℝ):
    let d:=fun i k=>⟪londonBoundedScalarL2 μ (χ (home i,k)) (hχ _) (hEll _) (hB _) (u (home i) none),u (home i) (some i)⟫_ℝ
    weightedSq (fun a:S×Fin 3=>w a.1) (londonModeDipolePull home d p)≤3*σ*euclidSq p:=by
  intro d
  let f:=fun s:S=>∑i∈Finset.univ.filter (fun i=>home i=s),p i•u s (some i)
  have hF(s:S):‖f s‖^2=∑i∈Finset.univ.filter (fun i=>home i=s),(p i)^2:=by
    rw [←real_inner_self_eq_norm_sq]
    unfold f
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_left,inner_sum,Finset.mul_sum]
    simp_rw [real_inner_smul_right,hOrtho]
    simp only [Option.some.injEq]
    rw [show (∑j∈Finset.univ.filter (fun i=>home i=s),p i*(p j*(if i=j then 1 else 0)))=
      ∑j∈Finset.univ.filter (fun i=>home i=s),if i=j then p i*p j else 0 by
        apply Finset.sum_congr rfl;intro j _;split <;> ring]
    simp [Finset.sum_ite_eq,hi,pow_two]
  let X:=fun a:S×Fin 3=>londonBoundedScalarL2 μ (χ a) (hχ a) (hEll a.1) (hB a) (u a.1 none)
  have hX(a:S×Fin 3):‖X a‖≤ell a.1:=by
    have H:=london_bounded_scalar_l2_norm μ (χ a) (hχ a) (hEll a.1) (hB a) (u a.1 none)
    have Hn:‖u a.1 none‖=1:=by
      have H:=hOrtho a.1 none none
      rw [if_pos rfl,real_inner_self_eq_norm_sq] at H
      nlinarith [norm_nonneg (u a.1 none)]
    exact H.trans_eq (by rw [Hn,mul_one])
  have hPull(a:S×Fin 3):londonModeDipolePull home d p a=⟪X a,f a.1⟫_ℝ:=by
    unfold londonModeDipolePull f
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_right]
    have H:home i=a.1:=(Finset.mem_filter.mp hi).2
    simp [d,X,H]
  have hPoint(a:S×Fin 3):w a.1*(londonModeDipolePull home d p a)^2≤σ*‖f a.1‖^2:=by
    rw [hPull]
    have H:|⟪X a,f a.1⟫_ℝ|≤ell a.1*‖f a.1‖:=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hX a) (norm_nonneg _))
    have H2:=pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs,mul_pow] at H2
    calc
      _≤w a.1*(ell a.1^2*‖f a.1‖^2):=mul_le_mul_of_nonneg_left H2 (hw _)
      _=(w a.1*ell a.1^2)*‖f a.1‖^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (hσ _) (sq_nonneg _)
  unfold weightedSq
  calc
    _≤∑a:S×Fin 3,σ*‖f a.1‖^2:=Finset.sum_le_sum (fun a _=>hPoint a)
    _=3*σ*euclidSq p:=by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      simp only [hF]
      change (∑s:S,3*(σ*∑i∈Finset.univ.filter (fun i=>home i=s),p i^2))=_
      simp_rw [←mul_assoc,←Finset.mul_sum]
      unfold euclidSq
      rw [Finset.sum_fiberwise]
#print axioms actual_london_physical_mode_dipole_pull_bound
end
end LondonLower
