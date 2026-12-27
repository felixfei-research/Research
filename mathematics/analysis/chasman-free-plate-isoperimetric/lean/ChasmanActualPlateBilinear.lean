import ChasmanActualHaarWeakGraph

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1200000

def plateBallPair {d:ℕ}(u v:(Fin d→ℝ)→ℝ):ℝ:=
  ∫x in actualOriginBall d,u x*v x

def plateBallBilinear {d:ℕ}(σ τ:ℝ)
    (G g:Fin d→(Fin d→ℝ)→ℝ)(H h:Fin d→Fin d→(Fin d→ℝ)→ℝ):ℝ:=
  (1-σ)*(∑j,∑k,plateBallPair (H j k) (h j k))+
  σ*(∑j,∑k,plateBallPair (H j j) (h k k))+
  τ*(∑j,plateBallPair (G j) (g j))

lemma plate_ball_pair_comm {d:ℕ}(u v:(Fin d→ℝ)→ℝ):plateBallPair u v=plateBallPair v u:=by
  unfold plateBallPair;simp_rw [mul_comm (u _) (v _)]

lemma plate_ball_pair_affine {d:ℕ}{a b c e:(Fin d→ℝ)→ℝ}
    (ha:MemLp a 2 (volume.restrict (actualOriginBall d)))
    (hb:MemLp b 2 (volume.restrict (actualOriginBall d)))
    (hc:MemLp c 2 (volume.restrict (actualOriginBall d)))
    (he:MemLp e 2 (volume.restrict (actualOriginBall d)))(t:ℝ):
    plateBallPair (fun x=>a x+t*b x) (fun x=>c x+t*e x)=
    plateBallPair a c+t*plateBallPair a e+t*plateBallPair b c+t^2*plateBallPair b e:=by
  let μ:=volume.restrict (actualOriginBall d)
  have I₁:Integrable (fun x=>a x*c x) μ:=ha.integrable_mul hc
  have I₂:Integrable (fun x=>t*(a x*e x)) μ:=(ha.integrable_mul he).const_mul t
  have I₃:Integrable (fun x=>t*(b x*c x)) μ:=(hb.integrable_mul hc).const_mul t
  have I₄:Integrable (fun x=>t^2*(b x*e x)) μ:=(hb.integrable_mul he).const_mul (t^2)
  unfold plateBallPair
  change (∫x,(a x+t*b x)*(c x+t*e x) ∂μ)=_
  have E:(fun x=>(a x+t*b x)*(c x+t*e x))=
    (fun x=>a x*c x+t*(a x*e x)+t*(b x*c x)+t^2*(b x*e x)):=by funext x;ring
  rw [E]
  calc
    _ = (∫x,a x*c x+t*(a x*e x)+t*(b x*c x) ∂μ)+(∫x,t^2*(b x*e x) ∂μ):=
      integral_add ((I₁.add I₂).add I₃) I₄
    _ = ((∫x,a x*c x+t*(a x*e x) ∂μ)+(∫x,t*(b x*c x) ∂μ))+
        (∫x,t^2*(b x*e x) ∂μ):=by
      congr 1
      exact integral_add (I₁.add I₂) I₃
    _ = _ :=by
      have I:(∫x,a x*c x+t*(a x*e x) ∂μ)=(∫x,a x*c x ∂μ)+(∫x,t*(a x*e x) ∂μ):=integral_add I₁ I₂
      rw [I]
      simp only [integral_const_mul]
      rfl

lemma plate_ball_mass_affine {d:ℕ}{a b:(Fin d→ℝ)→ℝ}
    (ha:MemLp a 2 (volume.restrict (actualOriginBall d)))
    (hb:MemLp b 2 (volume.restrict (actualOriginBall d)))(t:ℝ):
    (∫x in actualOriginBall d,(a x+t*b x)^2)=
    (∫x in actualOriginBall d,(a x)^2)+2*t*plateBallPair a b+t^2*(∫x in actualOriginBall d,(b x)^2):=by
  have H:=plate_ball_pair_affine ha hb ha hb t
  rw [plate_ball_pair_comm b a] at H
  unfold plateBallPair at H ⊢
  simp_rw [pow_two] at H ⊢
  linarith only [H]

lemma plate_ball_bilinear_symm {d:ℕ}(σ τ:ℝ)
    (G g:Fin d→(Fin d→ℝ)→ℝ)(H h:Fin d→Fin d→(Fin d→ℝ)→ℝ):
    plateBallBilinear σ τ G g H h=plateBallBilinear σ τ g G h H:=by
  unfold plateBallBilinear
  have E:(∑j,∑k,plateBallPair (H j j) (h k k))=(∑j,∑k,plateBallPair (h j j) (H k k)):=by
    rw [Finset.sum_comm];simp_rw [plate_ball_pair_comm (H _ _) (h _ _)]
  rw [E];simp_rw [plate_ball_pair_comm (H _ _) (h _ _),plate_ball_pair_comm (G _) (g _)]

lemma plate_ball_bilinear_self {d:ℕ}{σ τ:ℝ}
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H):
    plateBallBilinear σ τ G G H H=(∫x in actualOriginBall d,plateWeakEnergy σ τ G H x):=by
  rw [plate_weak_energy_integral_expand hW]
  unfold plateBallBilinear plateBallPair
  simp_rw [pow_two]

lemma plate_ball_bilinear_affine_self {d:ℕ}{σ τ:ℝ}
    {F f:(Fin d→ℝ)→ℝ}{G g:Fin d→(Fin d→ℝ)→ℝ}{H h:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H)(hw:PlateWeakH2 (actualOriginBall d) f g h)(t:ℝ):
    plateBallBilinear σ τ (fun j x=>G j x+t*g j x) (fun j x=>G j x+t*g j x)
      (fun j k x=>H j k x+t*h j k x) (fun j k x=>H j k x+t*h j k x)=
    plateBallBilinear σ τ G G H H+2*t*plateBallBilinear σ τ G g H h+
      t^2*plateBallBilinear σ τ g g h h:=by
  unfold plateBallBilinear
  simp_rw [plate_ball_pair_affine (hW.2.2.1 _ _) (hw.2.2.1 _ _) (hW.2.2.1 _ _) (hw.2.2.1 _ _),
    plate_ball_pair_affine (hW.2.1 _) (hw.2.1 _) (hW.2.1 _) (hw.2.1 _)]
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
  have ET:(∑j,∑k,plateBallPair (h j j) (H k k))=(∑j,∑k,plateBallPair (H j j) (h k k)):=by
    rw [Finset.sum_comm];simp_rw [plate_ball_pair_comm (h _ _) (H _ _)]
  rw [ET]
  simp_rw [plate_ball_pair_comm (h _ _) (H _ _),plate_ball_pair_comm (g _) (G _)]
  ring

#print axioms plate_ball_mass_affine
#print axioms plate_ball_bilinear_self
#print axioms plate_ball_bilinear_affine_self
end
end ChasmanFreePlate
