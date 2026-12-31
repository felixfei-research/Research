import GarrigueActualWeakTransport
import GarrigueFiniteRankTail

set_option maxHeartbeats 1200000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open FermionicCompactness
variable {X K:Type*} [MeasurableSpace X] {μ:Measure X} [Fintype K]
local notation "L" => Lp ℂ 2 μ

def complexCellIndicator (Q:K→Set X) (hQ:∀ j,MeasurableSet (Q j))
    (hF:∀ j,μ (Q j)≠⊤) (j:K) : L := indicatorConstLp 2 (hQ j) (hF j) (1:ℂ)

def complexCellSpan (Q:K→Set X) (hQ:∀ j,MeasurableSet (Q j))
    (hF:∀ j,μ (Q j)≠⊤) : Submodule ℂ L :=
  Submodule.span ℂ (range (complexCellIndicator Q hQ hF))

instance (Q:K→Set X) (hQ:∀ j,MeasurableSet (Q j)) (hF:∀ j,μ (Q j)≠⊤) :
    FiniteDimensional ℂ (complexCellSpan Q hQ hF) :=
  FiniteDimensional.span_of_finite ℂ (finite_range _)

def complexCellApprox (Q:K→Set X) (hQ:∀ j,MeasurableSet (Q j))
    (hF:∀ j,μ (Q j)≠⊤) (u:X→ℂ) : L :=
  ∑ j, ((cellMean (μ:=μ) (Q j) (fun x=>(u x).re):ℂ)+
      Complex.I*(cellMean (μ:=μ) (Q j) (fun x=>(u x).im):ℂ)) • complexCellIndicator Q hQ hF j

theorem complexCellApprox_mem (Q:K→Set X) (hQ:∀ j,MeasurableSet (Q j))
    (hF:∀ j,μ (Q j)≠⊤) (u:X→ℂ) :
    complexCellApprox Q hQ hF u∈complexCellSpan Q hQ hF := by
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact Submodule.subset_span (mem_range_self j)

theorem complexCellApprox_ae (Q:K→Set X) (hQ:∀ j,MeasurableSet (Q j))
    (hF:∀ j,μ (Q j)≠⊤) (u:X→ℂ) :
    (complexCellApprox Q hQ hF u:X→ℂ)=ᵐ[μ]
      (fun x=>(finiteCellApproximation (μ:=μ) Q (fun y=>(u y).re) x:ℂ)+
        Complex.I*(finiteCellApproximation (μ:=μ) Q (fun y=>(u y).im) x:ℂ)) := by
  let c j := ((cellMean (μ:=μ) (Q j) (fun x=>(u x).re):ℂ)+
      Complex.I*(cellMean (μ:=μ) (Q j) (fun x=>(u x).im):ℂ))
  let f j := c j • complexCellIndicator Q hQ hF j
  have hf j : (f j:X→ℂ)=ᵐ[μ] (Q j).indicator (fun _=>c j) := by
    filter_upwards [Lp.coeFn_smul (c j) (complexCellIndicator Q hQ hF j),
      indicatorConstLp_coeFn (hs:=hQ j) (hμs:=hF j) (c:=(1:ℂ)) (p:=2)] with x hx hy
    change f j x=c j*complexCellIndicator Q hQ hF j x at hx
    rw [hx,show complexCellIndicator Q hQ hF j x=(Q j).indicator (fun _=>1) x from hy]
    by_cases h:x∈Q j <;> simp [h]
  have hsum (s:Finset K) : ((∑ j∈s,f j:L):X→ℂ)=ᵐ[μ] fun x=>∑ j∈s,f j x := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Lp.coeFn_zero ℂ 2 μ
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ j∈s,f j),ih] with x hx hy
      simpa only [Finset.sum_insert ha,Pi.add_apply,hy] using hx
  refine (hsum Finset.univ).trans ?_
  filter_upwards [ae_all_iff.mpr hf] with x hx
  simp_rw [hx,finiteCellApproximation,Complex.ofReal_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:x∈Q j <;> simp [h,c]

theorem complexCellProjection_error [SigmaFinite μ] (Q:K→Set X) (hQ:∀ j,MeasurableSet (Q j))
    (hF:∀ j,μ (Q j)≠⊤) (u:X→ℂ) (hu:MemLp u 2 μ) :
    ‖hu.toLp u-(complexCellSpan Q hQ hF).starProjection (hu.toLp u)‖^2≤
      (∫ x,((u x).re-finiteCellApproximation (μ:=μ) Q (fun y=>(u y).re) x)^2 ∂μ)+
      (∫ x,((u x).im-finiteCellApproximation (μ:=μ) Q (fun y=>(u y).im) x)^2 ∂μ) := by
  let P:=complexCellApprox Q hQ hF u
  let S:=complexCellSpan Q hQ hF
  have hP:P∈S:=complexCellApprox_mem Q hQ hF u
  have hmin : ‖hu.toLp u-S.starProjection (hu.toLp u)‖≤‖hu.toLp u-P‖ := by
    rw [Submodule.starProjection_minimal]
    have hbd : BddBelow (range (fun q:S=>‖hu.toLp u-q.val‖)) :=
      ⟨0,by rintro y ⟨x,hx⟩; rw [←hx]; exact norm_nonneg _⟩
    exact ciInf_le hbd ⟨P,hP⟩
  have hE : ‖hu.toLp u-P‖^2=
      ∫ x,‖u x-(fun x=>(finiteCellApproximation (μ:=μ) Q (fun y=>(u y).re) x:ℂ)+
        Complex.I*(finiteCellApproximation (μ:=μ) Q (fun y=>(u y).im) x:ℂ)) x‖^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def] 
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (hu.toLp u) P,hu.coeFn_toLp,complexCellApprox_ae Q hQ hF u] with x hx hy hz
    rw [real_inner_self_eq_norm_sq,hx,Pi.sub_apply,hy,hz]
  have hR : Integrable (fun x=>((u x).re-finiteCellApproximation (μ:=μ) Q (fun y=>(u y).re) x)^2) μ := by
    apply (memLp_two_iff_integrable_sq _).mp
    · exact ((hu.continuousLinearMap_comp Complex.reCLM).sub (finiteCellApproximation_memLp μ Q hQ hF _))
    exact ((hu.continuousLinearMap_comp Complex.reCLM).sub (finiteCellApproximation_memLp μ Q hQ hF _)).aestronglyMeasurable
  have hI : Integrable (fun x=>((u x).im-finiteCellApproximation (μ:=μ) Q (fun y=>(u y).im) x)^2) μ := by
    exact (memLp_two_iff_integrable_sq (((hu.continuousLinearMap_comp Complex.imCLM).sub (finiteCellApproximation_memLp μ Q hQ hF _)).aestronglyMeasurable)).mp
      ((hu.continuousLinearMap_comp Complex.imCLM).sub (finiteCellApproximation_memLp μ Q hQ hF _))
  have hEq x : ‖u x-((finiteCellApproximation (μ:=μ) Q (fun y=>(u y).re) x:ℂ)+
      Complex.I*(finiteCellApproximation (μ:=μ) Q (fun y=>(u y).im) x:ℂ))‖^2=
      ((u x).re-finiteCellApproximation (μ:=μ) Q (fun y=>(u y).re) x)^2+
      ((u x).im-finiteCellApproximation (μ:=μ) Q (fun y=>(u y).im) x)^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im,pow_two]
  simp_rw [hEq] at hE
  rw [integral_add hR hI] at hE
  exact (pow_le_pow_left₀ (norm_nonneg _) hmin 2).trans_eq hE

#print axioms complexCellApprox_mem
#print axioms complexCellApprox_ae
#print axioms complexCellProjection_error
end GarrigueFull
