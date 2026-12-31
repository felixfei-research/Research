import SemidiskWeakHarmonicUnique
import SemidiskHalfPlaneTrace
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal
namespace SemidiskPhysical

theorem partial_support_subset {φ:Point→ℝ} (v:Point) :
    tsupport (fun p=>fderiv ℝ φ p v)⊆tsupport φ :=
  (closure_mono (fun p hp=>Function.mem_support.mpr (fun H=>hp (by change fderiv ℝ φ p v=0;rw [H];simp)) :
    Function.support (fun p=>fderiv ℝ φ p v)⊆Function.support (fderiv ℝ φ))).trans
    (tsupport_fderiv_subset ℝ)

theorem actual_halfplane_source {φ:Point→ℝ} (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
    (∫ p:Point,max p.2 0*planarLaplacian φ p)=∫ x:ℝ,φ (x,0) := by
  obtain ⟨A,hA⟩:=hc.isBounded.exists_norm_le
  let R:=max A 0+1
  have hR:0<R:=by dsimp [R]; positivity
  have H0 (p:Point) (hp:R≤‖p‖) : p∉tsupport φ := by
    intro H
    have H1:=hA p H
    dsimp [R] at hp
    linarith [le_max_left A 0]
  let dx:=fun p:Point=>fderiv ℝ φ p (axis 0)
  let dy:=fun p:Point=>fderiv ℝ φ p (axis 1)
  let dxx:=fun p:Point=>fderiv ℝ dx p (axis 0)
  let dyy:=fun p:Point=>fderiv ℝ dy p (axis 1)
  have hdx:ContDiff ℝ ∞ dx:=contDiff_partial hφ 0
  have hdy:ContDiff ℝ ∞ dy:=contDiff_partial hφ 1
  have hX:Continuous dxx:=(contDiff_partial hdx 0).continuous
  have hY:Continuous dyy:=(contDiff_partial hdy 1).continuous
  have hD {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x y:ℝ) :
      HasDerivAt (fun t=>f (t,y)) (fderiv ℝ f (x,y) (axis 0)) x := by
    have H:HasDerivAt (fun t:ℝ=>(t,y)) (1,0) x:=(hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x H)
  have hV {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x y:ℝ) :
      HasDerivAt (fun t=>f (x,t)) (fderiv ℝ f (x,y) (axis 1)) y := by
    have H:HasDerivAt (fun t:ℝ=>(x,t)) (0,1) y:=(hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y H)
  have hx (p:Point) (hp:R≤‖p‖):dx p=0:=notMem_tsupport_iff_eventuallyEq.1
    (fun h=>H0 p hp (partial_support_subset _ h)) |>.self_of_nhds
  have hy (p:Point) (hp:R≤‖p‖):dy p=0:=notMem_tsupport_iff_eventuallyEq.1
    (fun h=>H0 p hp (partial_support_subset _ h)) |>.self_of_nhds
  have hxx (p:Point) (hp:R≤‖p‖):dxx p=0:=notMem_tsupport_iff_eventuallyEq.1
    (fun h=>H0 p hp (partial_support_subset _ (partial_support_subset _ h))) |>.self_of_nhds
  have hyy (p:Point) (hp:R≤‖p‖):dyy p=0:=notMem_tsupport_iff_eventuallyEq.1
    (fun h=>H0 p hp (partial_support_subset _ (partial_support_subset _ h))) |>.self_of_nhds
  let T:SemidiskModel.CartesianTest:={
    test:=φ, dx:=dx, dy:=dy,dxx:=dxx,dyy:=dyy,R:=R,rad:=hR,
    regularX:=hX,regularY:=hY,
    xLeft:=fun y=>hx _ (by rw [Prod.norm_def];simp only [Real.norm_eq_abs,abs_neg,abs_of_pos hR];exact le_max_left _ _),
    xRight:=fun y=>hx _ (by rw [Prod.norm_def];simp only [Real.norm_eq_abs,abs_of_pos hR];exact le_max_left _ _),
    yTop:=fun x=>hy _ (by rw [Prod.norm_def];simp only [Real.norm_eq_abs,abs_of_pos hR];exact le_max_right _ _),
    testTop:=fun x=>notMem_tsupport_iff_eventuallyEq.1
      (H0 (x,R) (by rw [Prod.norm_def];simp only [Real.norm_eq_abs,abs_of_pos hR];exact le_max_right _ _)) |>.self_of_nhds,
    outsideX:=fun p hp=>hxx _ (by
      rw [Prod.norm_def];exact (show R≤‖p.1‖ from by rw [Real.norm_eq_abs];exact le_of_not_gt (fun h=>hp ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩)).trans (le_max_left _ _)),
    outsideY:=fun p hp=>hyy _ (by rw [Prod.norm_def,show ‖p.2‖=|p.2| from Real.norm_eq_abs _,abs_of_pos (hR.trans hp)];exact hp.le.trans (le_max_right _ _)),
    derivXX:=fun x y=>hD hdx x y,derivY:=fun x y=>hV hφ x y,derivYY:=fun x y=>hV hdy x y,
    intLiftX:=by
      rw [←Measure.volume_eq_prod]
      exact ((continuous_snd.max continuous_const).mul hX).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _).mul_left,
    intLiftY:=by
      rw [←Measure.volume_eq_prod]
      exact ((continuous_snd.max continuous_const).mul hY).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _).mul_left}
  have H:=SemidiskModel.positive_half_plane_source T
  rw [←Measure.volume_eq_prod] at H
  have hE : planarLaplacian φ=T.laplacian := by
    funext p
    unfold planarLaplacian SemidiskModel.CartesianTest.laplacian
    rw [Fin.sum_univ_two]
  rw [hE]
  exact H

#print axioms actual_halfplane_source
end SemidiskPhysical
