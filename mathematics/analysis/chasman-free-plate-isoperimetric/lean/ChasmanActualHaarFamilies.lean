import ChasmanHaarAverageL2

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2500000

lemma plate_ortho_joint_continuous {d:ℕ}:
    Continuous (fun z:PlateOG d×(Fin d→ℝ)=>plateOrthoEquiv z.1 z.2):=by
  apply continuous_pi
  intro i
  change Continuous (fun z:PlateOG d×(Fin d→ℝ)=>∑k,(z.1:Matrix (Fin d) (Fin d) ℝ) i k*z.2 k)
  apply continuous_finset_sum
  intro k hk
  exact ((continuous_apply k).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))).mul
    ((continuous_apply k).comp continuous_snd)

lemma plate_ortho_joint_inv_continuous {d:ℕ}:
    Continuous (fun z:PlateOG d×(Fin d→ℝ)=>plateOrthoEquiv z.1⁻¹ z.2):=
  plate_ortho_joint_continuous.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)

def plateHaarRotF {d:ℕ}(w:PlateOG d→ℝ)(F:(Fin d→ℝ)→ℝ)(R:PlateOG d)(x:Fin d→ℝ):ℝ:=
  w R*plateRotFun R⁻¹ F x
def plateHaarRotG {d:ℕ}(w:PlateOG d→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(j:Fin d)(R:PlateOG d)(x:Fin d→ℝ):ℝ:=
  w R*plateRotGrad R⁻¹ G j x
def plateHaarRotH {d:ℕ}(w:PlateOG d→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(j l:Fin d)(R:PlateOG d)(x:Fin d→ℝ):ℝ:=
  w R*plateRotHess R⁻¹ H j l x

lemma plateHaarRotF_meas {d:ℕ}{w:PlateOG d→ℝ}(hw:Measurable w)
    {F:(Fin d→ℝ)→ℝ}(hF:Measurable F):
    Measurable (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotF w F z.1 z.2):=
  (hw.comp measurable_fst).mul (hF.comp plate_ortho_joint_inv_continuous.measurable)

lemma plate_ortho_inv_entry_meas {d:ℕ}(k j:Fin d):
    Measurable (fun z:PlateOG d×(Fin d→ℝ)=>((z.1⁻¹:PlateOG d):Matrix (Fin d) (Fin d) ℝ) k j):=by
  have h0:Continuous (fun z:PlateOG d×(Fin d→ℝ)=>((z.1⁻¹:PlateOG d):Matrix (Fin d) (Fin d) ℝ)):=
    continuous_subtype_val.comp (continuous_inv.comp continuous_fst)
  have h1:Continuous (fun z:PlateOG d×(Fin d→ℝ)=>((z.1⁻¹:PlateOG d):Matrix (Fin d) (Fin d) ℝ) k):=
    (continuous_apply k).comp h0
  exact ((continuous_apply j).comp h1).measurable

lemma plateHaarRotG_meas {d:ℕ}{w:PlateOG d→ℝ}(hw:Measurable w)
    {G:Fin d→(Fin d→ℝ)→ℝ}(hG:∀k,Measurable (G k))(j:Fin d):
    Measurable (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotG w G j z.1 z.2):=by
  unfold plateHaarRotG plateRotGrad
  apply (hw.comp measurable_fst).mul
  exact Finset.measurable_sum _ (fun k _=>(plate_ortho_inv_entry_meas k j).mul
    ((hG k).comp plate_ortho_joint_inv_continuous.measurable))

lemma plateHaarRotH_meas {d:ℕ}{w:PlateOG d→ℝ}(hw:Measurable w)
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hH:∀k m,Measurable (H k m))(j l:Fin d):
    Measurable (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotH w H j l z.1 z.2):=by
  unfold plateHaarRotH plateRotHess
  apply (hw.comp measurable_fst).mul
  exact Finset.measurable_sum _ (fun k _=>(plate_ortho_inv_entry_meas k j).mul
    (Finset.measurable_sum _ (fun m _=>(plate_ortho_inv_entry_meas m l).mul
      ((hH k m).comp plate_ortho_joint_inv_continuous.measurable))))

lemma plate_ortho_grad_mass {d:ℕ}(R:PlateOG d)
    {G:Fin d→(Fin d→ℝ)→ℝ}(hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d))):
    (∑j,∫x in actualOriginBall d,(plateRotGrad R G j x)^2)=∑j,∫x in actualOriginBall d,(G j x)^2:=by
  rw [←integral_finset_sum _ (fun j _=>(plate_ortho_grad_memLp R hG j).integrable_sq)]
  simp_rw [plate_ortho_grad_sq]
  rw [(plate_ortho_map_ball R).integral_comp (plateOrthoEquiv R).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x=>∑j,G j x^2)]
  exact integral_finset_sum _ (fun j _=>(hG j).integrable_sq)

lemma plate_ortho_hess_mass {d:ℕ}(R:PlateOG d)
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hH:∀j k,MemLp (H j k) 2 (volume.restrict (actualOriginBall d))):
    (∑j,∑l,∫x in actualOriginBall d,(plateRotHess R H j l x)^2)=∑j,∑k,∫x in actualOriginBall d,(H j k x)^2:=by
  let μ:=volume.restrict (actualOriginBall d)
  have hL(j l:Fin d):MemLp (plateRotHess R H j l) 2 μ:=by
    convert memLp_finset_sum' (Finset.univ:Finset (Fin d))
      (fun k _=>(plate_ortho_grad_memLp R (hH k) l).const_mul ((R:Matrix (Fin d) (Fin d) ℝ) k j)) using 1
    funext x;simp [plateRotHess,plateRotGrad,Finset.sum_apply]
  have HA:(∫x,∑j,∑l,(plateRotHess R H j l x)^2 ∂μ)=
      ∑j,∑l,∫x,(plateRotHess R H j l x)^2 ∂μ:=by
    rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun l _=>(hL j l).integrable_sq))]
    exact Finset.sum_congr rfl (fun j _=>integral_finset_sum _ (fun l _=>(hL j l).integrable_sq))
  rw [←HA]
  simp_rw [plate_ortho_hess_sq]
  rw [(plate_ortho_map_ball R).integral_comp (plateOrthoEquiv R).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x=>∑j,∑l,H j l x^2)]
  rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun l _=>(hH j l).integrable_sq))]
  exact Finset.sum_congr rfl (fun j _=>integral_finset_sum _ (fun l _=>(hH j l).integrable_sq))

/-- Exact product L² admission for the weighted rotation of every
measurable physical H² graph field, with bounded scalar weights. -/
theorem plate_weighted_ortho_families_memLp {d:ℕ}(w:PlateOG d→ℝ)(hw:Measurable w)
    {C:ℝ}(hC:0≤C)(hwb:∀R,|w R|≤C)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (T:PlateWeakH2 (actualOriginBall d) F G H)
    (hF:Measurable F)(hG:∀j,Measurable (G j))(hH:∀j k,Measurable (H j k)):
    let ν:=plateOGHaar d
    let μ:=volume.restrict (actualOriginBall d)
    MemLp (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotF w F z.1 z.2) 2 (ν.prod μ) ∧
      (∀j,MemLp (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotG w G j z.1 z.2) 2 (ν.prod μ)) ∧
      (∀j k,MemLp (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotH w H j k z.1 z.2) 2 (ν.prod μ)):=by
  let ν:=plateOGHaar d
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have hSq(R:PlateOG d):(w R)^2≤C^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hwb R) 2
  have hHF(R:PlateOG d):MemLp (plateRotFun R F) 2 μ:=plate_ortho_memLp R T.1
  have hHG(R:PlateOG d)(j:Fin d):MemLp (plateRotGrad R G j) 2 μ:=plate_ortho_grad_memLp R T.2.1 j
  have hHH(R:PlateOG d)(j k:Fin d):MemLp (plateRotHess R H j k) 2 μ:=(plate_ortho_weakH2 R T).2.2.1 j k
  intro ν' μ'
  refine ⟨?_,?_,?_⟩
  · change MemLp (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotF w F z.1 z.2) 2 (ν.prod μ)
    apply plate_family_product_memLp ν μ (plateHaarRotF w F) (plateHaarRotF_meas hw hF)
      (fun R=>(hHF R⁻¹).const_mul (w R)) (M:=C^2*(∫x,F x^2 ∂μ)) (by positivity)
    intro R
    unfold plateHaarRotF plateRotFun
    rw [show (fun x=>(w R*F (plateOrthoEquiv R⁻¹ x))^2)=
      (fun x=>(w R)^2*(F (plateOrthoEquiv R⁻¹ x))^2) from funext (fun x=>by ring),integral_const_mul,
      (plate_ortho_map_ball R⁻¹).integral_comp (plateOrthoEquiv R⁻¹).toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x=>F x^2)]
    exact mul_le_mul_of_nonneg_right (hSq R) (integral_nonneg (fun _=>sq_nonneg _))
  · intro j
    apply plate_family_product_memLp ν μ (plateHaarRotG w G j) (plateHaarRotG_meas hw hG j)
      (fun R=>(hHG R⁻¹ j).const_mul (w R)) (M:=C^2*(∑k,∫x,(G k x)^2 ∂μ))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>sq_nonneg _))))
    intro R
    unfold plateHaarRotG
    simp only [mul_pow,integral_const_mul]
    have H1:(∫x,(plateRotGrad R⁻¹ G j x)^2 ∂μ)≤∑k,∫x,(plateRotGrad R⁻¹ G k x)^2 ∂μ:=
      Finset.single_le_sum (f:=fun k:Fin d=>∫x,(plateRotGrad R⁻¹ G k x)^2 ∂μ) (fun _ _=>integral_nonneg (fun _=>sq_nonneg _)) (Finset.mem_univ j)
    change _≤∑k,∫x in actualOriginBall d,(plateRotGrad R⁻¹ G k x)^2 at H1
    rw [plate_ortho_grad_mass R⁻¹ T.2.1] at H1
    exact mul_le_mul (hSq R) H1 (integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _)
  · intro j k
    apply plate_family_product_memLp ν μ (plateHaarRotH w H j k) (plateHaarRotH_meas hw hH j k)
      (fun R=>(hHH R⁻¹ j k).const_mul (w R)) (M:=C^2*(∑l,∑m,∫x,(H l m x)^2 ∂μ))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>sq_nonneg _)))))
    intro R
    unfold plateHaarRotH
    simp only [mul_pow,integral_const_mul]
    have H1:(∫x,(plateRotHess R⁻¹ H j k x)^2 ∂μ)≤∑m,∫x,(plateRotHess R⁻¹ H j m x)^2 ∂μ:=
      Finset.single_le_sum (f:=fun m:Fin d=>∫x,(plateRotHess R⁻¹ H j m x)^2 ∂μ)
        (fun _ _=>integral_nonneg (fun _=>sq_nonneg _)) (Finset.mem_univ k)
    have H2:(∑m,∫x,(plateRotHess R⁻¹ H j m x)^2 ∂μ)≤∑l,∑m,∫x,(plateRotHess R⁻¹ H l m x)^2 ∂μ:=
      Finset.single_le_sum (f:=fun l:Fin d=>∑m,∫x,(plateRotHess R⁻¹ H l m x)^2 ∂μ)
        (fun _ _=>Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>sq_nonneg _))) (Finset.mem_univ j)
    change _≤∑l,∑m,∫x in actualOriginBall d,(plateRotHess R⁻¹ H l m x)^2 at H2
    rw [plate_ortho_hess_mass R⁻¹ T.2.2.1] at H2
    exact mul_le_mul (hSq R) (H1.trans H2) (integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _)

#print axioms plate_ortho_joint_continuous
#print axioms plate_weighted_ortho_families_memLp
end
end ChasmanFreePlate
