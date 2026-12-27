import ChasmanActualHaarFirstSector

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1400000

lemma plate_ortho_axis_column {d:ℕ}(R:PlateOG d)(k j:Fin d):
    plateOrthoEquiv R (plateRadialAxis k 1) j=plateEntryWeight j k R:=by
  change ((R:Matrix (Fin d) (Fin d) ℝ)*ᵥplateRadialAxis k 1) j=_
  unfold Matrix.mulVec dotProduct plateRadialAxis plateEntryWeight
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma plate_ortho_entry_dot {d:ℕ}(R:PlateOG d)(j k:Fin d):
    plateEntryWeight j k R=plateRadialAxis j 1⬝ᵥplateOrthoEquiv R (plateRadialAxis k 1):=by
  rw [plate_axis_dot,plate_ortho_axis_column]

lemma plate_entry_product_integrable {d:ℕ}(i j k l:Fin d):
    Integrable (fun R:PlateOG d=>plateEntryWeight i j R*plateEntryWeight k l R) (plateOGHaar d):=by
  apply (integrable_const (1:ℝ)).mono' ((plate_entry_meas i j).mul (plate_entry_meas k l)).aestronglyMeasurable
  refine Eventually.of_forall (fun R=>?_)
  rw [Real.norm_eq_abs,abs_mul]
  have E:=mul_le_mul (plate_ortho_entry_abs_le R i j) (plate_ortho_entry_abs_le R k l)
    (abs_nonneg _) zero_le_one
  simpa [plateEntryWeight] using E

lemma plate_row_transport {d:ℕ}(R S:PlateOG d)(i l j:Fin d)
    (hS:plateOrthoEquiv S (plateRadialAxis i 1)=plateRadialAxis l 1):
    plateEntryWeight l j (S*R)=plateEntryWeight i j R:=by
  rw [plate_ortho_entry_dot (S*R),plate_ortho_apply_mul,←hS,plate_ortho_dot_product,←plate_ortho_entry_dot]

lemma plate_reflect_row {d:ℕ}(k:Fin d)(R:PlateOG d)(i j:Fin d):
    let S:=plateReflection (plateRadialAxis k 1) (by rw [plate_axis_dot_self];norm_num)
    plateEntryWeight i j (S*R)=if i=k then -plateEntryWeight i j R else plateEntryWeight i j R:=by
  dsimp only
  rw [←plate_ortho_axis_column,plate_ortho_apply_mul,plate_reflection_apply,plate_axis_dot_self,plate_axis_dot]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_one,plateRadialAxis,plateEntryWeight]
  rw [plate_ortho_axis_column,plate_ortho_axis_column]
  unfold plateEntryWeight
  split_ifs with h
  · subst i;ring
  · ring

/-- Exact orthogonality of matrix entries of normalized Haar O(d).
Only left invariance is used, via row signs, row rotations and the
literal matrix column normalization. -/
theorem plate_haar_entry_orthogonality {d:ℕ}(i j k l:Fin d):
    (∫R,plateEntryWeight i j R*plateEntryWeight k l R ∂(plateOGHaar d))=
      if i=k∧j=l then 1/(d:ℝ) else 0:=by
  let ν:=plateOGHaar d
  by_cases hik:i=k
  · subst k
    have hSame(a:Fin d):(∫R,plateEntryWeight a j R*plateEntryWeight a l R ∂ν)=
      ∫R,plateEntryWeight i j R*plateEntryWeight i l R ∂ν:=by
      have hR:actualRadius (plateRadialAxis i 1)=actualRadius (plateRadialAxis a 1):=by
        rw [plate_axis_radius i 1 zero_le_one,plate_axis_radius a 1 zero_le_one]
      obtain ⟨S,hS⟩:=plate_ortho_sphere_transitive _ _ hR
      have H: (∫R,plateEntryWeight a j (S*R)*plateEntryWeight a l (S*R) ∂ν)=
        ∫R,plateEntryWeight a j R*plateEntryWeight a l R ∂ν:=
        (measurePreserving_mul_left ν S).integral_comp (MeasurableEquiv.mulLeft S).measurableEmbedding
          (fun R=>plateEntryWeight a j R*plateEntryWeight a l R)
      simpa only [plate_row_transport _ S i a _ hS] using H.symm
    have hColumn(R:PlateOG d):∑a,plateEntryWeight a j R*plateEntryWeight a l R=if j=l then 1 else 0:=by
      have H:=congrFun (congrFun (plate_ortho_transpose_mul R) j) l
      rw [Matrix.mul_apply,Matrix.one_apply] at H
      exact H
    have hC:(∫R,∑a,plateEntryWeight a j R*plateEntryWeight a l R ∂ν)=if j=l then 1 else 0:=by
      simp_rw [hColumn]
      simp [integral_const,measureReal_univ_eq_one]
    rw [integral_finset_sum _ (fun a _=>plate_entry_product_integrable a j a l)] at hC
    have hEq:(∑a,∫R,plateEntryWeight a j R*plateEntryWeight a l R ∂ν)=
      ∑_:Fin d,∫R,plateEntryWeight i j R*plateEntryWeight i l R ∂ν:=
      Finset.sum_congr rfl (fun a _=>hSame a)
    rw [hEq] at hC
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hC
    have hd:0<(d:ℝ):=by exact_mod_cast (show 0<d from Nat.zero_lt_of_lt i.isLt)
    change (∫R,plateEntryWeight i j R*plateEntryWeight i l R ∂ν)=if i=i∧j=l then 1/(d:ℝ) else 0
    simp only [true_and]
    by_cases hjl:j=l
    · rw [if_pos hjl] at hC ⊢
      apply (eq_div_iff hd.ne').2
      linarith only [hC]
    · rw [if_neg hjl] at hC ⊢
      exact (mul_eq_zero.mp hC).resolve_left hd.ne'
  · let S:=plateReflection (plateRadialAxis i 1) (by rw [plate_axis_dot_self];norm_num)
    have HH:(∫R,plateEntryWeight i j (S*R)*plateEntryWeight k l (S*R) ∂ν)=
      ∫R,plateEntryWeight i j R*plateEntryWeight k l R ∂ν:=
      (measurePreserving_mul_left ν S).integral_comp (MeasurableEquiv.mulLeft S).measurableEmbedding
        (fun R=>plateEntryWeight i j R*plateEntryWeight k l R)
    have HI(R:PlateOG d):plateEntryWeight i j (S*R)= -plateEntryWeight i j R:=by
      have H:=plate_reflect_row i R i j
      simpa [S] using H
    have HK(R:PlateOG d):plateEntryWeight k l (S*R)=plateEntryWeight k l R:=by
      have H:=plate_reflect_row i R k l
      simpa [S,Ne.symm hik] using H
    simp_rw [HI,HK,neg_mul,integral_neg] at HH
    rw [if_neg (fun h=>hik h.1)]
    linarith only [HH]

#print axioms plate_haar_entry_orthogonality
end
end ChasmanFreePlate
