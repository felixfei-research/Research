import CircumradiusReuleaux
import CircumradiusHausdorff

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

theorem minimumEnclosingRadius_surjective_isometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (f : E→E) (hf : Isometry f) (hs : Function.Surjective f) :
    minimumEnclosingRadius (f '' K)=minimumEnclosingRadius K := by
  have hR (b : E) : enclosingRadiusAt (f '' K) (f b)=enclosingRadiusAt K b := by
    unfold enclosingRadiusAt
    rw [image_image]
    congr 2
    funext z
    exact (dist_eq_norm (f z) (f b)).symm.trans ((hf.dist_eq z b).trans (dist_eq_norm z b))
  unfold minimumEnclosingRadius
  congr 1
  ext r
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨b,rfl⟩ := hs y
    exact ⟨b,(hR b).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨f b,hR b⟩

theorem periodic_continuous_integral_interval (f : ℝ→ℝ) (hC : Continuous f)
    (p : ℝ) (hP : Function.Periodic f p) (a : ℝ) :
    (∫ x in a..a+p,f x)=(∫ x in (0:ℝ)..p,f x) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ:=volume) 0 a) (hC.intervalIntegrable (μ:=volume) a (a+p))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ:=volume) 0 p) (hC.intervalIntegrable (μ:=volume) p (a+p))
  have h3 : (∫ x in p..a+p,f x)=(∫ x in (0:ℝ)..a,f x) := by
    have h := intervalIntegral.integral_comp_add_right (a:=0) (b:=a) f p
    have he : (fun x=>f (x+p))=f := funext hP
    rw [he,zero_add] at h
    exact h.symm
  linarith only [h1,h2,h3]

set_option maxHeartbeats 1300000 in
theorem cauchyConvexPerimeter_plane_rigid
    (K : Set ℂ) (hK : IsCompact K) (hN : K.Nonempty)
    (a q : ℂ) (flip : Bool) (hq : ‖q‖=1) :
    cauchyConvexPerimeter (planeRigidMap a q flip '' K)=cauchyConvexPerimeter K := by
  unfold cauchyConvexPerimeter
  simp_rw [planeRigidMap_width K hK hN a q flip hq]
  have hc := planarWidth_continuous K hK
  have hp := planarWidth_periodic K hK hN
  cases flip
  · simp only [Bool.false_eq_true,if_false]
    rw [intervalIntegral.integral_comp_sub_right]
    rw [zero_sub,show Real.pi-q.arg= -q.arg+Real.pi by ring]
    exact periodic_continuous_integral_interval _ hc _ hp _
  · simp only [if_true]
    let f := fun t=>planarWidth K (-t)
    change (∫ θ in (0:ℝ)..Real.pi,f (θ-q.arg))=_
    rw [intervalIntegral.integral_comp_sub_right]
    unfold f
    rw [intervalIntegral.integral_comp_neg]
    rw [zero_sub,show -(Real.pi-q.arg)=q.arg-Real.pi by ring,neg_neg]
    simpa only [sub_add_cancel] using
      periodic_continuous_integral_interval _ hc _ hp (q.arg-Real.pi)

theorem actual_rigid_rectangle_eigenvalue (Ω : Set ℂ) (hO : IsOpen Ω) (hC : Convex ℝ Ω)
    (hB : Bornology.IsBounded Ω) (hN : Ω.Nonempty)
    (x y : ℝ) (hx : 0<x) (hy : 0<y)
    (a q : ℂ) (flip : Bool) (hq : ‖q‖=1)
    (hCl : closure Ω=planeRigidMap a q flip '' closedAxisRectangle x y) :
    cauchyConvexPerimeter (closure Ω)=4*(x+y) ∧
      sSup (admissibleLargestHessianParameters Ω)=(Real.pi/(2*Real.sqrt (x^2+y^2)))^2 := by
  obtain ⟨hK,hCK,hNK⟩ := closedAxisRectangle_basic x y hx hy
  have hNN : (closedAxisRectangle x y).Nonempty := hNK.mono interior_subset
  refine ⟨?_,?_⟩
  · rw [hCl,cauchyConvexPerimeter_plane_rigid _ hK hNN _ _ _ hq,closedAxisRectangle_perimeter x y hx hy]
  · obtain ⟨b,hb,hμ⟩ := largest_hessian_principal_eigenvalue_eq_circumradius Ω hO hC hB hN
    have hM := minimumEnclosingRadius_eq_of_minimizer _ hB.isCompact_closure
      (hN.mono subset_closure) b hb
    have hR := minimumEnclosingRadius_surjective_isometry (closedAxisRectangle x y)
      (planeRigidMap a q flip) (planeRigidMap_isometry a q flip hq)
      (planeRigidMap_surjective a q flip hq)
    obtain ⟨hR0,hMin⟩ := closedAxisRectangle_circumcenter x y hx hy
    rw [hμ,←hM,hCl,hR,minimumEnclosingRadius_eq_of_minimizer _ hK hNN 0 hMin,hR0]

theorem any_rigid_rectangles_fixed_perimeter_shrink (P : ℝ) (hP : 0<P)
    (Ω : ℕ→Set ℂ) (hO : ∀ n,IsOpen (Ω n)) (hC : ∀ n,Convex ℝ (Ω n))
    (hB : ∀ n,Bornology.IsBounded (Ω n)) (hN : ∀ n,(Ω n).Nonempty)
    (x y : ℕ→ℝ) (hx : ∀ n,0<x n) (hy : ∀ n,0<y n)
    (a q : ℕ→ℂ) (flip : ℕ→Bool) (hq : ∀ n,‖q n‖=1)
    (hCl : ∀ n,closure (Ω n)=planeRigidMap (a n) (q n) (flip n) '' closedAxisRectangle (x n) (y n))
    (hPer : ∀ n,cauchyConvexPerimeter (closure (Ω n))=P)
    (hShrink : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n=>sSup (admissibleLargestHessianParameters (Ω n))) atTop
      (𝓝 (4*Real.pi^2/P^2)) := by
  have hEq (n : ℕ) : sSup (admissibleLargestHessianParameters (Ω n))=shrinkingRectangleEigenvalue P (y n) := by
    obtain ⟨h1,h2⟩ := actual_rigid_rectangle_eigenvalue (Ω n) (hO n) (hC n) (hB n) (hN n)
      (x n) (y n) (hx n) (hy n) (a n) (q n) (flip n) (hq n) (hCl n)
    have hxy : x n=P/4-y n := by rw [hPer n] at h1; linarith
    rw [h2,hxy]
    rfl
  rw [show (fun n=>sSup (admissibleLargestHessianParameters (Ω n)))=
    (fun n=>shrinkingRectangleEigenvalue P (y n)) from funext hEq]
  exact (shrinkingRectangleEigenvalue_limit P hP).comp hShrink

#print axioms minimumEnclosingRadius_surjective_isometry
#print axioms cauchyConvexPerimeter_plane_rigid
#print axioms actual_rigid_rectangle_eigenvalue
#print axioms any_rigid_rectangles_fixed_perimeter_shrink
end
end Circumradius
