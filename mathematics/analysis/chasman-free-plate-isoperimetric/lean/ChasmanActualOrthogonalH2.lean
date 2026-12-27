import ChasmanActualOrthogonalWeak

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2500000

lemma plate_ball_weak_partial_sum {d:ℕ}{ι:Type*}[Fintype ι](j:Fin d)
    {F D:ι→(Fin d→ℝ)→ℝ}
    (hF:∀i,MemLp (F i) 2 (volume.restrict (actualOriginBall d)))
    (hD:∀i,MemLp (D i) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀i,PlateWeakPartialOn (actualOriginBall d) j (F i) (D i)):
    PlateWeakPartialOn (actualOriginBall d) j (fun x=>∑i,F i x) (fun x=>∑i,D i x):=by
  intro φ hφ hS hSub
  let μ:=volume.restrict (actualOriginBall d)
  have hφL:MemLp φ 2 μ:=by
    change MemLp φ 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall];exact plate_memLp_continuous_radiusBall hφ.continuous
  have hφD:MemLp (platePartial φ j) 2 μ:=by
    change MemLp (platePartial φ j) 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall];exact plate_memLp_continuous_radiusBall
      ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  simp_rw [Finset.sum_mul]
  change (∫x,∑i,(F i*platePartial φ j) x ∂μ)=-(∫x,∑i,(D i*φ) x ∂μ)
  rw [integral_finset_sum _ (fun i _=>(hF i).integrable_mul hφD),
    integral_finset_sum _ (fun i _=>(hD i).integrable_mul hφL),←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _=>hW i φ hφ hS hSub)

theorem plate_ortho_weakH2 {d:ℕ}(R:PlateOG d)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (T:PlateWeakH2 (actualOriginBall d) F G H):
    PlateWeakH2 (actualOriginBall d) (plateRotFun R F) (plateRotGrad R G) (plateRotHess R H):=by
  have HG(k:Fin d):MemLp (plateRotFun R (G k)) 2 (volume.restrict (actualOriginBall d)):=
    plate_ortho_memLp R (T.2.1 k)
  have HH(k l:Fin d):MemLp (plateRotGrad R (H k) l) 2 (volume.restrict (actualOriginBall d)):=
    plate_ortho_grad_memLp R (T.2.2.1 k) l
  have HW(k l:Fin d):PlateWeakPartialOn (actualOriginBall d) l
      (plateRotFun R (G k)) (plateRotGrad R (H k) l):=
    plate_ortho_weak_partial R (T.2.1 k) (T.2.2.1 k) (T.2.2.2.2 k) l
  refine ⟨plate_ortho_memLp R T.1,plate_ortho_grad_memLp R T.2.1,?_,
    plate_ortho_weak_partial R T.1 T.2.1 T.2.2.2.1,?_⟩
  · intro j l
    convert memLp_finset_sum' (Finset.univ:Finset (Fin d))
      (fun k _=>(HH k l).const_mul ((R:Matrix (Fin d) (Fin d) ℝ) k j)) using 1
    funext x;simp [plateRotHess,plateRotGrad,Finset.sum_apply]
  · intro j l
    exact plate_ball_weak_partial_sum l
      (fun k=>(HG k).const_mul ((R:Matrix (Fin d) (Fin d) ℝ) k j))
      (fun k=>(HH k l).const_mul ((R:Matrix (Fin d) (Fin d) ℝ) k j))
      (fun k=>plate_weak_partial_const_mul (HW k l) _)

lemma plate_ortho_column_sq {d:ℕ}(R:PlateOG d)(a:Fin d→ℝ):
    (∑j,(∑k,(R:Matrix (Fin d) (Fin d) ℝ) k j*a k)^2)=∑k,(a k)^2:=by
  have H:=plate_ortho_dot_product (R⁻¹) a a
  simp only [plate_ortho_apply,plate_ortho_inv_matrix,Matrix.mulVec,Matrix.transpose_apply,dotProduct,←pow_two] at H
  exact H

lemma plate_ortho_grad_sq {d:ℕ}(R:PlateOG d)(G:Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):
    (∑j,(plateRotGrad R G j x)^2)=∑j,(G j (plateOrthoEquiv R x))^2:=
  plate_ortho_column_sq R (fun j=>G j (plateOrthoEquiv R x))

lemma plate_ortho_hess_sq {d:ℕ}(R:PlateOG d)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):
    (∑j,∑l,(plateRotHess R H j l x)^2)=∑k,∑m,(H k m (plateOrthoEquiv R x))^2:=by
  unfold plateRotHess
  rw [Finset.sum_comm]
  calc
    _=∑l,∑k,(∑m,(R:Matrix (Fin d) (Fin d) ℝ) m l*H k m (plateOrthoEquiv R x))^2:=by
      exact Finset.sum_congr rfl (fun l _=>plate_ortho_column_sq R (fun k=>∑m,(R:Matrix (Fin d) (Fin d) ℝ) m l*H k m (plateOrthoEquiv R x)))
    _=∑k,∑l,(∑m,(R:Matrix (Fin d) (Fin d) ℝ) m l*H k m (plateOrthoEquiv R x))^2:=Finset.sum_comm
    _=_:=Finset.sum_congr rfl (fun k _=>plate_ortho_column_sq R (fun m=>H k m (plateOrthoEquiv R x)))

lemma plate_ortho_row_dot {d:ℕ}(R:PlateOG d)(k m:Fin d):
    (∑j,(R:Matrix (Fin d) (Fin d) ℝ) k j*(R:Matrix (Fin d) (Fin d) ℝ) m j)=actualDelta k m:=by
  have H:=congrFun (congrFun (plate_ortho_mul_transpose R) k) m
  simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,actualDelta] using H

lemma plate_ortho_trace {d:ℕ}(R:PlateOG d)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):
    (∑j,plateRotHess R H j j x)=∑k,H k k (plateOrthoEquiv R x):=by
  unfold plateRotHess
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  simp_rw [←mul_assoc,←Finset.sum_mul,plate_ortho_row_dot,actualDelta,ite_mul,zero_mul,one_mul]
  simp

theorem plate_ortho_energy_point {d:ℕ}(R:PlateOG d)(σ τ:ℝ)
    (G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):
    plateWeakEnergy σ τ (plateRotGrad R G) (plateRotHess R H) x=
      plateWeakEnergy σ τ G H (plateOrthoEquiv R x):=by
  unfold plateWeakEnergy
  rw [plate_ortho_grad_sq,plate_ortho_hess_sq,plate_ortho_trace]

def PlateBallNormalizedTrial.rotate {d:ℕ}(R:PlateOG d)(T:PlateBallNormalizedTrial d):PlateBallNormalizedTrial d where
  F:=plateRotFun R T.F
  G:=plateRotGrad R T.G
  H:=plateRotHess R T.H
  weak:=plate_ortho_weakH2 R T.weak
  mean:=by
    change (∫x in actualOriginBall d,T.F (plateOrthoEquiv R x))=0
    exact ((plate_ortho_map_ball R).integral_comp (plateOrthoEquiv R).toHomeomorph.toMeasurableEquiv.measurableEmbedding T.F).trans T.mean
  mass:=by
    change (∫x in actualOriginBall d,(T.F (plateOrthoEquiv R x))^2)=1
    exact ((plate_ortho_map_ball R).integral_comp (plateOrthoEquiv R).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x=>T.F x^2)).trans T.mass

theorem plate_ortho_trial_energy {d:ℕ}(R:PlateOG d)(σ τ:ℝ)(T:PlateBallNormalizedTrial d):
    (PlateBallNormalizedTrial.rotate R T).energy σ τ=T.energy σ τ:=by
  unfold PlateBallNormalizedTrial.energy PlateBallNormalizedTrial.rotate
  simp only [plate_ortho_energy_point]
  exact (plate_ortho_map_ball R).integral_comp (plateOrthoEquiv R).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (plateWeakEnergy σ τ T.G T.H)

#print axioms plate_ortho_weakH2
#print axioms plate_ortho_energy_point
#print axioms plate_ortho_trial_energy
end
end ChasmanFreePlate
