import NeutralFrohlichActualRegularizedRadialIBP
import NeutralFrohlichActualRadialDomination
import NeutralFrohlichActualRadialLimit
import NeutralFrohlichActualFixedRadialFrame

/-! The singular short vector has genuine weak divergence equal to the
actual scalar short field, tested against arbitrary C¹ scalar functions.
Regularization, null center, compact local domination and DCT are
all explicit. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram

def radialWeakIntegrand (ε:ℝ) (χ:ℝ→ℝ) (φ:PhysSpace→ℝ) (x:PhysSpace):ℝ :=
  φ x*regularizedRadialDiv ε χ x +
  ∑ l,regularizedRadialH ε χ l x*fderiv ℝ φ x (physBasis l)

def singularWeakIntegrand (χ:ℝ→ℝ) (φ:PhysSpace→ℝ) (x:PhysSpace):ℝ :=
  φ x*unitRadialShort χ x+
  ∑ l,unitRadialH χ l x*fderiv ℝ φ x (physBasis l)

lemma radial_weak_integrand_continuous (ε:ℝ) (hε:0<ε) (χ:ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ):
    Continuous (radialWeakIntegrand ε χ φ) := by
  have hd : Continuous (regularizedRadialDiv ε χ) := by
    have hEq : regularizedRadialDiv ε χ=(fun x=>∑ l,fderiv ℝ (regularizedRadialH ε χ l) x (physBasis l)):=
      funext fun x=>(regularized_radial_divergence_formula ε hε χ hχ x).symm
    rw [hEq]
    exact continuous_finset_sum _ (fun l _=> ((contDiff_one_iff_fderiv.mp (regularized_radial_H_contDiff ε hε χ hχ l)).2).clm_apply continuous_const)
  exact (hφ.continuous.mul hd).add (continuous_finset_sum _ (fun l _ =>
    (regularized_radial_H_contDiff ε hε χ hχ l).continuous.mul
      (((contDiff_one_iff_fderiv.mp hφ).2).clm_apply continuous_const)))

lemma radial_test_bound (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) :
    ∃ C:ℝ,0≤C ∧ ∀ x:PhysSpace,‖x‖≤1→|φ x|≤C ∧ ∀ l,|fderiv ℝ φ x (physBasis l)|≤C := by
  let K:=Metric.closedBall (0:PhysSpace) 1
  have hK:=isCompact_closedBall (0:PhysSpace) 1
  obtain ⟨C0,h0⟩ := hK.bddAbove_image hφ.continuous.norm.continuousOn
  obtain ⟨C1,h1⟩ := hK.bddAbove_image ((contDiff_one_iff_fderiv.mp hφ).2.norm.continuousOn)
  let C:=max 0 (max C0 C1)
  refine ⟨C,le_max_left _ _,?_⟩
  intro x hx
  have hxK:x∈K:=by simpa [K,Metric.mem_closedBall,dist_zero_right] using hx
  have h0x:|φ x|≤C0:=by simpa only [Real.norm_eq_abs] using h0 ⟨x,hxK,rfl⟩
  have h1x:‖fderiv ℝ φ x‖≤C1:=h1 ⟨x,hxK,rfl⟩
  refine ⟨h0x.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro l
  have hh:|fderiv ℝ φ x (physBasis l)|≤‖fderiv ℝ φ x‖:=by
    have h:‖fderiv ℝ φ x (physBasis l)‖≤‖fderiv ℝ φ x‖*‖physBasis l‖:=(fderiv ℝ φ x).le_opNorm _
    simpa [Real.norm_eq_abs,physBasis.orthonormal.norm_eq_one l] using h
  exact hh.trans (h1x.trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem actual_radial_weak_dominated (ε:ℝ) (hε:0<ε) (χ:ℝ→ℝ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (hχb:∀ t,|χ t|≤1)
    (D:ℝ) (hD:0≤D) (hDb:∀ t,|deriv χ t|≤D) (φ:PhysSpace→ℝ)
    (C:ℝ) (hC:0≤C) (hCb:∀ x:PhysSpace,‖x‖≤1→|φ x|≤C ∧ ∀ l,|fderiv ℝ φ x (physBasis l)|≤C)
    (x:PhysSpace) (hx:x≠0):
    |radialWeakIntegrand ε χ φ x|≤(C*coulombPrefactor*(6+2*D))*radialCoreMajorant x := by
  have hc:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hM:0≤radialCoreMajorant x:=radial_core_majorant_nonneg x
  by_cases hr:‖x‖≤1
  · obtain ⟨hp,hp'⟩:=hCb x hr
    have hd:=regularized_radial_div_dominated ε hε χ hcut hχb D hD hDb x hx
    have hh(l:Fin 3):=regularized_radial_H_dominated ε hε χ hcut hχb l x hx
    have h1:|φ x*regularizedRadialDiv ε χ x|≤C*coulombPrefactor*(3+2*D)*radialCoreMajorant x:=by
      rw [abs_mul]
      have ht:=mul_le_mul hp hd (abs_nonneg _) (by positivity)
      linarith only [ht]
    have h2(l:Fin 3):|regularizedRadialH ε χ l x*fderiv ℝ φ x (physBasis l)|≤C*coulombPrefactor*radialCoreMajorant x:=by
      rw [abs_mul]
      have ht:=mul_le_mul (hh l) (hp' l) (abs_nonneg _) (by positivity)
      linarith only [ht]
    unfold radialWeakIntegrand
    have hs : |∑ l,regularizedRadialH ε χ l x*fderiv ℝ φ x (physBasis l)| ≤ 3*C*coulombPrefactor*radialCoreMajorant x := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        (∑ l:Fin 3,|regularizedRadialH ε χ l x*fderiv ℝ φ x (physBasis l)|)
             ≤ ∑ _ :Fin 3,C*coulombPrefactor*radialCoreMajorant x := Finset.sum_le_sum fun l _=>h2 l
        _ = _ := by simp;ring
    exact (abs_add_le _ _).trans ((add_le_add h1 hs).trans_eq (by ring))
  · have hR:1<‖x‖:=lt_of_not_ge hr
    have ht:(1/4:ℝ)<‖x‖^2:=by nlinarith only [hR,sq_nonneg (‖x‖-1)]
    have hk:x∉Metric.closedBall (0:PhysSpace) 1:=by simpa [Metric.mem_closedBall,dist_zero_right] using hr
    unfold radialWeakIntegrand radialCoreMajorant regularizedRadialDiv
    simp only [regularized_radial_H_exterior ε χ hcut _ x hR.le,zero_mul,Finset.sum_const_zero,hcut _ ht,
      cutoff_deriv_zero_on_open_tail χ (1/4) 0 hcut ht,mul_zero,zero_add,abs_zero,indicator_of_notMem hk]
    simp

lemma actual_radial_weak_integrand_limit (χ:ℝ→ℝ) (φ:PhysSpace→ℝ) (x:PhysSpace) (hx:x≠0):
    Tendsto (fun n=>radialWeakIntegrand (radialEps n) χ φ x) atTop (𝓝 (singularWeakIntegrand χ φ x)) := by
  unfold radialWeakIntegrand singularWeakIntegrand
  exact (tendsto_const_nhds.mul (regularized_radial_div_tendsto χ x hx)).add
    (tendsto_finset_sum _ fun l _=>(regularized_radial_H_tendsto χ l x hx).mul_const _)

theorem actual_radial_weak_divergence (χ:ℝ→ℝ) (hχ:ContDiff ℝ 1 χ) (hcut:∀ t>(1/4:ℝ),χ t=0)
    (hχb:∀ t,|χ t|≤1) (D:ℝ) (hD:0≤D) (hDb:∀ t,|deriv χ t|≤D)
    (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ):
    (∫ x,singularWeakIntegrand χ φ x)=0 := by
  obtain ⟨C,hC,hCb⟩:=radial_test_bound φ hφ
  have hne : ∀ᵐ x:PhysSpace ∂volume,x≠0 := by rw [ae_iff];simp
  have hI:Integrable (fun x=>(C*coulombPrefactor*(6+2*D))*radialCoreMajorant x) volume :=
    radial_core_majorant_integrable.const_mul _
  have hT := tendsto_integral_of_dominated_convergence
    (fun x=>(C*coulombPrefactor*(6+2*D))*radialCoreMajorant x)
    (fun n=>(radial_weak_integrand_continuous _ (radial_eps_pos n) χ hχ φ hφ).aestronglyMeasurable)
    hI
    (fun n=>hne.mono fun x hx=>by
      rw [Real.norm_eq_abs]; exact actual_radial_weak_dominated _ (radial_eps_pos n) χ hcut hχb D hD hDb φ C hC hCb x hx)
    (hne.mono fun x hx=>actual_radial_weak_integrand_limit χ φ x hx)
  have heq : (fun n=>∫ x,radialWeakIntegrand (radialEps n) χ φ x)=(fun _:ℕ=>0) :=
    funext fun n=>actual_regularized_radial_weak_zero _ (radial_eps_pos n) χ hχ hcut φ hφ
  rw [heq] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

theorem actual_fixed_radial_weak_divergence (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ):
    (∫ x,φ x*fixedRadialShort x+
      ∑ l,fixedRadialH l x*fderiv ℝ φ x (physBasis l))=0 := by
  obtain ⟨hχ,_,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  exact actual_radial_weak_divergence _ hχ hright hχb _ hD hDb φ hφ

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.radial_test_bound
#print axioms NeutralFrohlichGram.actual_radial_weak_dominated
#print axioms NeutralFrohlichGram.actual_radial_weak_integrand_limit
#print axioms NeutralFrohlichGram.actual_radial_weak_divergence
#print axioms NeutralFrohlichGram.actual_fixed_radial_weak_divergence
