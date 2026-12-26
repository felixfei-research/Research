import NativeFockR115

/-! Collision cutoff derivatives are dominated by the already
integrable physical nearest-separation singularity, uniformly
as the smoothing scale shrinks. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal RealInnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]

theorem collision_factor_directional (δ:ℝ)(i j:ι)(hij:i≠j)(X w:ι→PhysSpace):
    fderiv ℝ (collisionFactor δ i j) X w=
      -(deriv actualUnitCutoff (‖X i-X j‖^2/δ^2)*
        (2*inner ℝ (X i-X j) (w i-w j)/δ^2)) := by
  have hL:HasDerivAt (fun t:ℝ=>X+t•w) w 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add X
  have hD:HasFDerivAt (collisionFactor δ i j) (fderiv ℝ (collisionFactor δ i j) X) (X+(0:ℝ)•w):=by
    simpa using ((collision_factor_C1 δ i j).differentiable le_rfl X).hasFDerivAt
  have h1:=hD.comp_hasDerivAt 0 hL
  have h2:HasDerivAt (fun t:ℝ=>(X i-X j)+t•(w i-w j)) (w i-w j) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (w i-w j)).const_add (X i-X j)
  have h3:=h2.norm_sq.div_const (δ^2)
  simp only [zero_smul,add_zero] at h3
  have h4:=((actual_unit_cutoff_contDiff.differentiable le_rfl _).hasDerivAt.comp 0 h3).const_sub 1
  have he:(collisionFactor δ i j ∘ fun t:ℝ=>X+t•w)=(fun t:ℝ=>1-actualUnitCutoff (‖(X i-X j)+t•(w i-w j)‖^2/δ^2)):=by
    funext t
    simp [collisionFactor,hij,Pi.add_apply,Pi.smul_apply,smul_sub]
    congr 2 <;> abel
  rw [he] at h1
  simpa only [zero_smul,add_zero] using h1.deriv.symm.trans h4.deriv

theorem collision_factor_directional_bound (δ:ℝ)(hδ:0<δ)(i j:ι)(X w:ι→PhysSpace)
    (hx:Function.Injective X):
    |fderiv ℝ (collisionFactor δ i j) X w|≤4*cutoffMass⁻¹*‖w‖*√(nearestSquareSum X) := by
  have hJ:0≤nearestSquareSum X:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hcm:=cutoff_mass_pos
  have hRhs:0≤4*cutoffMass⁻¹*‖w‖*√(nearestSquareSum X):=by positivity
  by_cases hij:i=j
  · subst j
    rw [show collisionFactor δ i i=(fun _:ι→PhysSpace=>1) from by funext Y;simp [collisionFactor]]
    simp [hRhs]
  · rw [collision_factor_directional δ i j hij X w]
    let r:=‖X i-X j‖
    let s:=r^2/δ^2
    have hr:0<r:=norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij))
    by_cases hs:cutoffB≤s
    · rw [show deriv actualUnitCutoff s=0 by rw [(actual_unit_cutoff_bump_derivative s).deriv,cutoff_bump_after _ hs,neg_zero,zero_div]]
      simp [hRhs]
    · have hs':s≤1:=by
        have H:cutoffB≤1:=by norm_num [cutoffB]
        exact (lt_of_not_ge hs).le.trans H
      have hδ2:r^2≤δ^2:=by
        exact (div_le_one₀ (sq_pos_of_pos hδ)).mp hs'
      have hscale:r/δ^2≤r⁻¹:=by
        apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
        calc
          r=r⁻¹*r^2:=by field_simp [hr.ne']
          _≤r⁻¹*δ^2:=mul_le_mul_of_nonneg_left hδ2 (inv_nonneg.mpr hr.le)
      have hN:nearestSeparation X i≤r:=by
        change nearestSeparation X i≤‖X i-X j‖
        rw [←dist_eq_norm]
        exact actual_nearest_le_pair X i j (Ne.symm hij)
      have hrN:0<nearestSeparation X i:=nearestSeparation_pos X hx i
      have hInv:r⁻¹≤(nearestSeparation X i)⁻¹:=inv_le_inv₀ hr hrN |>.mpr hN
      have hInJ:(nearestSeparation X i)⁻¹^2≤nearestSquareSum X:=by
        exact Finset.single_le_sum (fun k _=>sq_nonneg ((nearestSeparation X k)⁻¹)) (Finset.mem_univ i)
      have hSqrt:(nearestSeparation X i)⁻¹≤√(nearestSquareSum X):=by
        have h:=Real.sqrt_le_sqrt hInJ
        rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (inv_nonneg.mpr hrN.le)] at h
        exact h
      have hw:‖w i-w j‖≤2*‖w‖:=(norm_sub_le _ _).trans (by linarith [norm_le_pi_norm w i,norm_le_pi_norm w j])
      rw [abs_neg,abs_mul,abs_div,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_nonneg (sq_nonneg δ)]
      calc
        _≤cutoffMass⁻¹*(2*(r*‖w i-w j‖)/δ^2):=by
          apply mul_le_mul (actual_unit_cutoff_deriv_bounded _) _ (by positivity) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)) (sq_nonneg δ)
        _≤4*cutoffMass⁻¹*‖w‖*(r/δ^2):=by
          calc
            _=2*cutoffMass⁻¹*(r/δ^2)*‖w i-w j‖:=by ring
            _≤2*cutoffMass⁻¹*(r/δ^2)*(2*‖w‖):=mul_le_mul_of_nonneg_left hw (by positivity)
            _=_:=by ring
        _≤_:=mul_le_mul_of_nonneg_left (hscale.trans (hInv.trans hSqrt)) (by positivity)

theorem finite_product_directional_bound {J:Type*}[DecidableEq J](s:Finset J)
    (f:J→(ι→PhysSpace)→ℝ)(X w:ι→PhysSpace)(B:ℝ)
    (hB:0≤B)(hd:∀ j∈s,DifferentiableAt ℝ (f j) X)
    (hf:∀ j∈s,|f j X|≤1)(hb:∀ j∈s,|fderiv ℝ (f j) X w|≤B):
    |fderiv ℝ (fun Y=>∏ j∈s,f j Y) X w|≤(s.card:ℝ)*B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hda:=hd a (Finset.mem_insert_self _ _)
    have hds:DifferentiableAt ℝ (fun Y=>∏ j∈s,f j Y) X:=by
      have H0:∀ j∈s,DifferentiableAt ℝ (f j) X:=fun j hj=>hd j (Finset.mem_insert_of_mem hj)
      clear ih hd hf hb hda ha
      induction s using Finset.induction_on with
      | empty => simpa using (differentiableAt_const : DifferentiableAt ℝ (fun _:ι→PhysSpace=>(1:ℝ)) X)
      | @insert b t hbt ih' =>
        simp_rw [Finset.prod_insert hbt]
        exact (H0 b (Finset.mem_insert_self _ _)).mul (ih' (fun j hj=>H0 j (Finset.mem_insert_of_mem hj)))
    have H:=ih (fun j hj=>hd j (Finset.mem_insert_of_mem hj))
      (fun j hj=>hf j (Finset.mem_insert_of_mem hj)) (fun j hj=>hb j (Finset.mem_insert_of_mem hj))
    have hP:|∏ j∈s,f j X|≤1:=by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _=>abs_nonneg _) (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
    have hprod:=hda.hasFDerivAt.mul hds.hasFDerivAt
    rw [Finset.card_insert_of_notMem ha,Nat.cast_succ]
    simp_rw [Finset.prod_insert ha]
    change |fderiv ℝ (f a * (fun Y=>∏ j∈s,f j Y)) X w|≤_
    rw [hprod.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply]
    change |f a X * fderiv ℝ (fun Y=>∏ j∈s,f j Y) X w+(∏ j∈s,f j X)*fderiv ℝ (f a) X w|≤_
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    have hA:=mul_le_mul (hf a (Finset.mem_insert_self _ _)) H (abs_nonneg _) (by norm_num : 0≤(1:ℝ))
    have hC:=mul_le_mul hP (hb a (Finset.mem_insert_self _ _)) (abs_nonneg _) (by norm_num : 0≤(1:ℝ))
    nlinarith only [hA,hC]

theorem collision_cutoff_directional_bound (δ:ℝ)(hδ:0<δ)(X w:ι→PhysSpace)
    (hx:Function.Injective X):
    |fderiv ℝ (collisionCutoff δ) X w|≤
      (Fintype.card ι:ℝ)^2*(4*cutoffMass⁻¹*‖w‖*√(nearestSquareSum X)) := by
  let B:=4*cutoffMass⁻¹*‖w‖*√(nearestSquareSum X)
  have hcm:=cutoff_mass_pos
  have hB:0≤B:=by unfold B;positivity
  have hf(i j:ι):|collisionFactor δ i j X|≤1:=by
    rw [abs_of_nonneg (collision_factor_bounds δ i j X).1]
    exact (collision_factor_bounds δ i j X).2
  have hh(i:ι):|fderiv ℝ (fun Y=>∏ j:ι,collisionFactor δ i j Y) X w|≤(Fintype.card ι:ℝ)*B:=by
    simpa using finite_product_directional_bound Finset.univ (collisionFactor δ i) X w B hB
      (fun j _=>(collision_factor_C1 δ i j).differentiable le_rfl X) (fun j _=>hf i j)
      (fun j _=>collision_factor_directional_bound δ hδ i j X w hx)
  unfold collisionCutoff
  have H:=finite_product_directional_bound Finset.univ
    (fun i Y=>∏ j:ι,collisionFactor δ i j Y) X w ((Fintype.card ι:ℝ)*B)
    (mul_nonneg (Nat.cast_nonneg _) hB)
    (fun i _=>(contDiff_prod (fun j _=>collision_factor_C1 δ i j)).differentiable le_rfl X)
    (fun i _=>by rw [Finset.abs_prod];exact Finset.prod_le_one (fun _ _=>abs_nonneg _) (fun j _=>hf i j))
    (fun i _=>hh i)
  simpa only [Finset.card_univ,pow_two,mul_assoc,B] using H

end NeutralFrohlichFock
