import RobinLocalizedRoofLimit
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RobinFull
set_option maxHeartbeats 1200000
theorem strip_limit_jensen (J:Set ℝ) (R F:ℝ→ℝ)
    (hR:ConcaveOn ℝ J R) (hF:ConvexOn ℝ J F) (hW:∀ x∈J,R x-F x=1) :
    ∀ x∈J,∀ y∈J,∀ a b:ℝ,0≤a→0≤b→a+b=1→F (a*x+b*y)=a*F x+b*F y := by
  intro x hx y hy a b ha hb hab
  have hxy : a*x+b*y∈J:=hF.1 hx hy ha hb hab
  have H1:=hR.2 hx hy ha hb hab
  have H2:=hF.2 hx hy ha hb hab
  simp only [smul_eq_mul] at H1 H2
  have h1:=hW x hx
  have h2:=hW y hy
  have h3:=hW _ hxy
  nlinarith [congrArg (fun t=>a*t) h1,congrArg (fun t=>b*t) h2]
theorem jensen_secant {J:Set ℝ} {F:ℝ→ℝ}
    (h:∀ x∈J,∀ y∈J,∀ a b:ℝ,0≤a→0≤b→a+b=1→F (a*x+b*y)=a*F x+b*F y)
    {x y z:ℝ} (hx:x∈J) (hz:z∈J) (hxy:x≤y) (hyz:y≤z) (hxz:x<z) :
    (z-x)*F y=(z-y)*F x+(y-x)*F z := by
  let a:ℝ:=(z-y)/(z-x)
  let b:ℝ:=(y-x)/(z-x)
  have ha:0≤a:=div_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hxz.le)
  have hb:0≤b:=div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxz.le)
  have hab:a+b=1:=by dsimp [a,b];field_simp [(sub_ne_zero.mpr hxz.ne')];ring
  have hEq:a*x+b*z=y:=by dsimp [a,b];field_simp [(sub_ne_zero.mpr hxz.ne')];ring
  have H:=h x hx z hz a b ha hb hab
  rw [hEq] at H
  dsimp [a,b] at H
  have H':=congrArg (fun t=>(z-x)*t) H
  dsimp only at H'
  field_simp [sub_ne_zero.mpr hxz.ne'] at H'
  linear_combination H'
theorem strip_limit_affine (J:Set ℝ) (R F:ℝ→ℝ)
    (hR:ConcaveOn ℝ J R) (hF:ConvexOn ℝ J F) (hW:∀ x∈J,R x-F x=1)
    (hCore:Ioo (-1/4:ℝ) (1/4)⊆J) :
    ∃ a b:ℝ,∀ x∈J,F x=a*x+b ∧ R x=a*x+b+1 := by
  have h:=strip_limit_jensen J R F hR hF hW
  have h0:(0:ℝ)∈J:=hCore (by norm_num)
  have h1:(1/8:ℝ)∈J:=hCore (by norm_num)
  let a:=8*(F (1/8)-F 0)
  let b:=F 0
  refine ⟨a,b,fun x hx=>?_⟩
  have H:F x=a*x+b:=by
    by_cases hX:x<0
    · have S:=jensen_secant h hx h1 hX.le (by norm_num : (0:ℝ)≤1/8) (by linarith : x<1/8)
      dsimp [a,b];nlinarith only [S]
    · have hX0:0≤x:=le_of_not_gt hX
      by_cases hX1:x≤1/8
      · have S:=jensen_secant h h0 h1 hX0 hX1 (by norm_num : (0:ℝ)<1/8)
        dsimp [a,b];nlinarith only [S]
      · have S:=jensen_secant h h0 hx (by norm_num : (0:ℝ)≤1/8) (le_of_not_ge hX1) (by linarith : (0:ℝ)<x)
        dsimp [a,b];nlinarith only [S]
  exact ⟨H,by linarith [hW x hx]⟩
#print axioms strip_limit_jensen
#print axioms jensen_secant
#print axioms strip_limit_affine
end RobinFull
