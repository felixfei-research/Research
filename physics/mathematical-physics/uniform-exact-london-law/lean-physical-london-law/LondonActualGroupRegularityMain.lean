import LondonActualGroupComponentDomain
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

/-- Genuine form bilinear integrability follows from membership of
all actual individual component slopes and absolute local nuclear
forms. No ad hoc integrability of a cross term is needed. -/
theorem actual_london_bilinear_integrability_of_admissible (b:I→E)(F H:(S→E)→ℝ)
    (hF:londonGroupFormAdmissible μ b F)(hH:londonGroupFormAdmissible μ b H):
    Integrable (londonOneBodyBilinearDensity b F H) (Measure.pi (fun _:S=>μ)):=by
  let ν:=Measure.pi (fun _:S=>μ)
  obtain ⟨hFL,hFS,hFV⟩:=hF
  obtain ⟨hHL,hHS,hHV⟩:=hH
  have hSl:∀i:S,∀j:I,Integrable (fun x:S→E=>londonSiteSlope F x i (b j)*londonSiteSlope H x i (b j)) ν:=fun i j=>(hFS i j).integrable_mul (hHS i j)
  have hV:∀i:S,Integrable (fun x:S→E=>(1-2*‖x i‖⁻¹)*F x*H x) ν:=by
    intro i
    let V:=fun x:S→E=>1-2*‖x i‖⁻¹
    have hVM:Measurable V:=by unfold V; measurability
    have hI:Integrable (fun x:S→E=>(|V x| *(F x)^2+|V x| *(H x)^2)/2) ν:=((hFV i).add (hHV i)).div_const 2
    apply hI.mono' ((hVM.aestronglyMeasurable.mul hFL.1).mul hHL.1)
    apply Eventually.of_forall
    intro x
    change ‖V x*F x*H x‖≤_
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    have h1:|F x| * |H x|≤((F x)^2+(H x)^2)/2:=by
      nlinarith only [sq_nonneg (|F x|-|H x|),sq_abs (F x),sq_abs (H x)]
    have h2:=mul_le_mul_of_nonneg_left h1 (abs_nonneg (V x))
    nlinarith only [h2]
  exact (integrable_finset_sum Finset.univ (fun i _=>(integrable_finset_sum Finset.univ (fun j _=>hSl i j)).add (hV i))).const_mul _

lemma london_ground_group_line_differentiable (φ:S→E→ℝ)(x:S→E)(i:S)(v:E)
    (hφ:DifferentiableAt ℝ (φ i) (x i)):
    DifferentiableAt ℝ (fun t:ℝ=>londonGroundProduct φ (londonSiteLine x i v t)) 0:=by
  have hEq:(fun t:ℝ=>londonGroundProduct φ (londonSiteLine x i v t))=
      fun t:ℝ=>φ i (x i+t•v)*(∏k∈Finset.univ.erase i,φ k (x k)):=by
    funext t
    unfold londonGroundProduct londonSiteLine
    rw [←Finset.mul_prod_erase Finset.univ (fun k=>φ k (Function.update x i (x i+t•v) k)) (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hEq]
  have hd:DifferentiableAt ℝ (φ i) (x i+(0:ℝ)•v):=by simpa using hφ
  exact (hd.comp 0 (actual_london_affine_deriv (x i) v 0).differentiableAt).mul_const _

lemma london_pair_group_line_differentiable (φ:S→E→ℝ)(ψ:E→E→ℝ)
    (hψ:Differentiable ℝ (fun p:E×E=>ψ p.1 p.2))
    (x:S→E)(i j k:S)(hij:i≠j)(v:E)
    (hφ:DifferentiableAt ℝ (φ k) (x k)):
    DifferentiableAt ℝ (fun t:ℝ=>londonPairOrbitalProduct φ ψ i j (londonSiteLine x k v t)) 0:=by
  by_cases hki:k=i
  · subst k
    have he:(fun t:ℝ=>londonPairOrbitalProduct φ ψ i j (londonSiteLine x i v t))=
        fun t:ℝ=>ψ (x i+t•v) (x j)*∏l∈(Finset.univ.erase i).erase j,φ l (x l):=by
      funext t
      unfold londonPairOrbitalProduct londonSiteLine
      rw [Function.update_self,Function.update_of_ne hij.symm]
      congr 1
      apply Finset.prod_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1]
    rw [he]
    have H:=((actual_london_affine_deriv (x i) v 0).prodMk (hasDerivAt_const (0:ℝ) (x j))).differentiableAt
    exact ((hψ _).comp 0 H).mul_const _
  · by_cases hkj:k=j
    · subst k
      have he:(fun t:ℝ=>londonPairOrbitalProduct φ ψ i j (londonSiteLine x j v t))=
          fun t:ℝ=>ψ (x i) (x j+t•v)*∏l∈(Finset.univ.erase i).erase j,φ l (x l):=by
        funext t
        unfold londonPairOrbitalProduct londonSiteLine
        rw [Function.update_self,Function.update_of_ne hij]
        congr 1
        apply Finset.prod_congr rfl
        intro l hl
        rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
      rw [he]
      have H:=((hasDerivAt_const (0:ℝ) (x i)).prodMk (actual_london_affine_deriv (x j) v 0)).differentiableAt
      exact ((hψ _).comp 0 H).mul_const _
    · have H:k∈(Finset.univ.erase i).erase j:=by simp [hki,hkj]
      have he:(fun t:ℝ=>londonPairOrbitalProduct φ ψ i j (londonSiteLine x k v t))=
          fun t:ℝ=>ψ (x i) (x j)*(φ k (x k+t•v)*∏l∈((Finset.univ.erase i).erase j).erase k,φ l (x l)):=by
        funext t
        unfold londonPairOrbitalProduct londonSiteLine
        rw [Function.update_of_ne (Ne.symm hki),Function.update_of_ne (Ne.symm hkj),
          ←Finset.mul_prod_erase _ (fun l=>φ l (Function.update x k (x k+t•v) l)) H,Function.update_self]
        congr 2
        apply Finset.prod_congr rfl
        intro l hl
        rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
      rw [he]
      have hd:DifferentiableAt ℝ (φ k) (x k+(0:ℝ)•v):=by simpa using hφ
      exact ((hd.comp 0 (actual_london_affine_deriv (x k) v 0).differentiableAt).mul_const _).const_mul _

/-- Exact physical one-body cost of the true normalized correlated
group trial with actual cutoff hydrogen and compact C¹ odd/odd pair
waves. The earlier a.e. differentiation and bilinear integration
hypotheses are now eliminated from the explicit construction. -/
theorem actual_london_smooth_correlated_one_body_form (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis I ℝ E)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)
    (s:S→ℝ)(hs:∀i,0<s i)
    (ψ:P→E→E→ℝ)(hψ:∀p,ContDiff ℝ 1 (fun z:E×E=>ψ p z.1 z.2))
    (hL:∀p x z,ψ p (-x) z= -ψ p x z)(hRt:∀p x z,ψ p x (-z)= -ψ p x z)
    (L:ℝ)(hLp:0≤L)
    (hSuppL:∀p x z,L≤‖x‖→ψ p x z=0)(hSuppR:∀p x z,L≤‖z‖→ψ p x z=0)
    (a d:P→S)(hpair:∀p,a p≠d p)(hDistinct:∀p q,p≠q→({a p,d p}:Finset S)≠{a q,d q})
    (r:S→S→ℝ):
    let φ:=fun i:S=>londonGroundCutOrbital μ χ (s i)
    let B:=londonGroupPairBudget μ ψ a d r
    let N:=fun p:P=>∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ
    let E0:=fun i:S=>londonHydrogenShiftedForm μ (φ i)
    Integrable (londonOneBodyBilinearDensity b (londonCorrelatedGroupTrial μ φ ψ a d r) (londonCorrelatedGroupTrial μ φ ψ a d r)) (Measure.pi (fun _:S=>μ)) ∧
    londonOneBodyForm μ b (londonCorrelatedGroupTrial μ φ ψ a d r)-(∑i,E0 i)=
      (∑p,((r (a p) (d p))^6)⁻¹*(londonPairAtomicForm μ b (ψ p)-N p*(E0 (a p)+E0 (d p))))/(1+B):=by
  intro φ B N E0
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  have hDom:=fun i:S=>actual_london_cutoff_atomic_form_domain μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out (hs i)
  have hCut:=fun i:S=>actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout (hs i)
  have hBasis:=fun i:S=>actual_london_cutoff_atomic_basis_form μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out (hs i)
  have hψDom:=fun p:P=>actual_london_smooth_compact_pair_form_domain μ hDim (ψ p) (hψ p) hLp (hSuppL p) (hSuppR p) b
  have hψSlM:=fun p:P=>fun j:I=>london_pair_smooth_slopes_continuous (ψ p) (hψ p) (b j)
  have hφ:∀i,MemLp (φ i) 2 μ:=fun i=>(hDom i).1
  have hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1:=fun i=>(hCut i).2.1.2
  have he:∀i x,φ i (-x)=φ i x:=fun i x=>(hCut i).2.2.1 _ _ (norm_neg _)
  have hAtom:∀i,Integrable (londonAtomicFormDensity b (φ i)) μ:=fun i=>(hBasis i).1
  have hGround:=actual_london_ground_group_form_admissible μ b φ hφ (fun i=>(hDom i).2.2.1) (fun i=>(hDom i).2.2.2.1)
  have hPair:=fun p:P=>actual_london_pair_group_form_admissible μ b φ hφ (fun i=>(hDom i).2.2.1) (fun i=>(hDom i).2.2.2.1)
    (ψ p) (hψDom p).1 (hψ p).continuous.measurable
    (fun j=>((hψDom p).2.1 j).1) (fun j=>((hψDom p).2.1 j).2)
    (fun j=>(hψSlM p j).1.measurable) (fun j=>(hψSlM p j).2.measurable)
    (hψDom p).2.2.1 (hψDom p).2.2.2.1 (a p) (d p) (hpair p)
  have hComp:∀p:Option P,londonGroupFormAdmissible μ b (londonGroupComponent φ ψ a d p):=by
    intro p
    cases p with
    | none => exact hGround
    | some p => exact hPair p
  have hInt:∀p q:Option P,Integrable (londonOneBodyBilinearDensity b (londonGroupComponent φ ψ a d p) (londonGroupComponent φ ψ a d q))
      (Measure.pi (fun _:S=>μ)):=fun p q=>actual_london_bilinear_integrability_of_admissible μ b _ _ (hComp p) (hComp q)
  have hAtomAE:∀ᵐx:E ∂μ,x≠0:=by rw [ae_iff]; simpa using (measure_singleton (μ:=μ) (0:E))
  have hAE:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀i:S,x i≠0:=by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae hAtomAE
  have hDiff:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀(p:Option P) i j,DifferentiableAt ℝ
       (fun t:ℝ=>londonGroupComponent φ ψ a d p (londonSiteLine x i (b j) t)) 0:=by
    filter_upwards [hAE] with x hx
    intro p i j
    cases p with
    | none => exact london_ground_group_line_differentiable φ x i (b j) ((hDom i).2.1 (x i) (hx i))
    | some p => exact london_pair_group_line_differentiable φ (ψ p) ((hψ p).differentiable (by norm_num)) x (a p) (d p) i (hpair p) (b j) ((hDom i).2.1 _ (hx i))
  have H:=actual_london_correlated_one_body_form_ledger μ b φ hφ hNorm he hAtom ψ (fun p=>(hψDom p).1) hL hRt
    (fun p=>(hψDom p).2.2.2.2.1) (fun p=>(hψDom p).2.2.2.2.2) a d hpair hDistinct r hDiff hInt
  refine ⟨H.1,?_⟩
  have hEq:∀i:S,londonAtomicForm μ b (φ i)=E0 i:=fun i=>(hBasis i).2
  simpa only [hEq] using H.2

#print axioms actual_london_bilinear_integrability_of_admissible
#print axioms actual_london_smooth_correlated_one_body_form
end
end LondonLower
