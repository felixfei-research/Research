import NeutralFrohlichActualUnitRadialVectors

/-! The genuine radial vector components have the specified scalar
divergence away from the singularity. We also derive explicit
regularized pointwise divergence, whose weak limit is separate. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram

def regularizedRadialH (ε:ℝ) (χ:ℝ→ℝ) (l:Fin 3) (x:PhysSpace):ℝ :=
  coulombPrefactor*χ (‖x‖^2)*⟪physBasis l,x⟫*regularizedInverse ε 0 x

def regularizedRadialDiv (ε:ℝ) (χ:ℝ→ℝ) (x:PhysSpace):ℝ :=
  coulombPrefactor*(χ (‖x‖^2)*(3*regularizedInverse ε 0 x-2*(regularizedInverse ε 0 x)^2*‖x‖^2)
    +2*deriv χ (‖x‖^2)*regularizedInverse ε 0 x*‖x‖^2)

theorem regularized_radial_H_contDiff (ε:ℝ) (hε:0<ε) (χ:ℝ→ℝ) (hχ:ContDiff ℝ 1 χ) (l:Fin 3):
    ContDiff ℝ 1 (regularizedRadialH ε χ l) := by
  have hd := hχ.comp (contDiff_id.norm_sq ℝ : ContDiff ℝ 1 (fun x:PhysSpace=>‖x‖^2))
  have hc : ContDiff ℝ 1 (fun x:PhysSpace=>⟪physBasis l,x⟫) := (innerSL ℝ (physBasis l)).contDiff
  exact ((contDiff_const.mul hd).mul hc).mul (regularizedInverse_contDiff ε hε 0)

theorem regularized_radial_H_exterior (ε:ℝ) (χ:ℝ→ℝ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (l:Fin 3) (x:PhysSpace) (hx:1≤‖x‖) :
    regularizedRadialH ε χ l x=0 := by
  have ht:(1/4:ℝ)<‖x‖^2 := by nlinarith only [hx,sq_nonneg (‖x‖-1)]
  simp [regularizedRadialH,hcut _ ht]

theorem regularized_radial_H_compact (ε:ℝ) (χ:ℝ→ℝ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (l:Fin 3) :
    HasCompactSupport (regularizedRadialH ε χ l) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhysSpace) 1) ?_
  intro x hx
  by_contra h
  have hh:1<‖x‖ := lt_of_not_ge (show ¬‖x‖≤1 from fun hy=>h (by simpa [Metric.mem_closedBall,dist_zero_right] using hy))
  exact hx (regularized_radial_H_exterior ε χ hcut l x hh.le)

lemma radial_H_derivative_along (ε:ℝ) (χ:ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (l:Fin 3) (x:PhysSpace) (hne:ε+‖x‖^2≠0) :
    HasDerivAt (fun t:ℝ=>regularizedRadialH ε χ l (x+t • physBasis l))
      (coulombPrefactor*(2*deriv χ (‖x‖^2)*⟪physBasis l,x⟫^2*regularizedInverse ε 0 x+
        χ (‖x‖^2)*regularizedInverse ε 0 x-
        2*χ (‖x‖^2)*⟪physBasis l,x⟫^2*(regularizedInverse ε 0 x)^2)) 0 := by
  let b:=physBasis l
  have hp : HasDerivAt (fun t:ℝ=>x+t • b) b 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add x
  have hn : HasDerivAt (fun t:ℝ=>‖x+t • b‖^2) (2*⟪b,x⟫) 0 := by
    simpa [real_inner_comm] using hp.norm_sq
  have hc := (hχ.differentiable le_rfl (‖x+(0:ℝ) • b‖^2)).hasDerivAt.comp 0 hn
  simp only [zero_smul,add_zero] at hc
  have hunit:⟪b,b⟫=1:=by
    simpa [b] using physBasis.orthonormal.inner_eq_one l
  have hco:HasDerivAt (fun t:ℝ=>⟪b,x+t • b⟫) 1 0 := by
    simpa [hunit] using (innerSL ℝ b).hasFDerivAt.comp_hasDerivAt 0 hp
  have hq := (hn.const_add ε).inv (by simpa using hne)
  have h := ((hc.const_mul coulombPrefactor).mul hco).mul hq
  convert h using 1
  · ext t
    simp [regularizedRadialH,regularizedInverse,b]
  · simp only [Function.comp_apply,Pi.mul_apply,Pi.inv_apply,zero_smul,add_zero,sub_zero,regularizedInverse,b,inv_pow]
    ring

theorem regularized_radial_H_directional (ε:ℝ) (hε:0<ε) (χ:ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (l:Fin 3) (x:PhysSpace):
    fderiv ℝ (regularizedRadialH ε χ l) x (physBasis l)=
      coulombPrefactor*(2*deriv χ (‖x‖^2)*⟪physBasis l,x⟫^2*regularizedInverse ε 0 x+
        χ (‖x‖^2)*regularizedInverse ε 0 x-
        2*χ (‖x‖^2)*⟪physBasis l,x⟫^2*(regularizedInverse ε 0 x)^2) := by
  have hp : HasDerivAt (fun t:ℝ=>x+t • physBasis l) (physBasis l) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (physBasis l)).const_add x
  have hF:HasFDerivAt (regularizedRadialH ε χ l) (fderiv ℝ (regularizedRadialH ε χ l) x) (x+(0:ℝ) • physBasis l):=by
    simpa only [zero_smul,add_zero] using ((regularized_radial_H_contDiff ε hε χ hχ l).differentiable le_rfl x).hasFDerivAt
  have hF' := hF.comp_hasDerivAt 0 hp
  have he := radial_H_derivative_along ε χ hχ l x (by positivity)
  exact hF'.deriv.symm.trans he.deriv

theorem regularized_radial_divergence_formula (ε:ℝ) (hε:0<ε) (χ:ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (x:PhysSpace):
    (∑ l,fderiv ℝ (regularizedRadialH ε χ l) x (physBasis l))=regularizedRadialDiv ε χ x := by
  simp_rw [regularized_radial_H_directional ε hε χ hχ]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  simp_rw [show ∀ l:Fin 3,2*deriv χ (‖x‖^2)*⟪physBasis l,x⟫^2*regularizedInverse ε 0 x =
    (2*deriv χ (‖x‖^2)*regularizedInverse ε 0 x)*⟪physBasis l,x⟫^2 from fun _=>by ring,
    show ∀ l:Fin 3,2*χ (‖x‖^2)*⟪physBasis l,x⟫^2*(regularizedInverse ε 0 x)^2 =
    (2*χ (‖x‖^2)*(regularizedInverse ε 0 x)^2)*⟪physBasis l,x⟫^2 from fun _=>by ring]
  rw [←Finset.mul_sum,←Finset.mul_sum,physBasis_sum_inner_sq]
  unfold regularizedRadialDiv
  ring

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.regularized_radial_H_contDiff
#print axioms NeutralFrohlichGram.regularized_radial_H_compact
#print axioms NeutralFrohlichGram.regularized_radial_H_directional
#print axioms NeutralFrohlichGram.regularized_radial_divergence_formula
