import LLLLandauThetaHolomorphic
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set

def landauTheta (a L : ℝ) (l : ℤ) (p : ℝ × ℝ) := torusTheta a L l p.1 p.2

theorem landau_theta_twisted {a L : ℝ} {M : ℕ} (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L) (l : ℤ) :
    landauTwisted L (landauTheta a L l) :=
  ⟨fun x y=>torusTheta_twist_x a L l x y,fun x y => torusTheta_period_y a L l x y hd hgrid⟩

theorem landau_theta_Dx {a L : ℝ} (hL : 1≤L) (l : ℤ) (x y : ℝ) :
    landauDx (landauTheta a L l) (x,y) =
    -(x:ℂ)*landauTheta a L l (x,y) +
      landauThetaConstant L*(Real.exp (-x^2/2):ℂ)*deriv (landauHol a L l) ((x:ℂ)-I*(y:ℂ)) := by
  let H := landauHol a L l
  let c := landauThetaConstant L
  let d := deriv H ((x:ℂ)-I*(y:ℂ))
  let E := (Real.exp (-x^2/2):ℂ)
  have hD : Differentiable ℂ H := landau_hol_entire hL l
  have h := (hD ((x:ℂ)-I*(y:ℂ))).hasDerivAt
  have hx : HasDerivAt (fun t : ℂ => H (t-I*(y:ℂ))) d (x:ℂ) := by
    simpa [d] using h.comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).sub_const (I*(y:ℂ)))
  have hxr := hx.comp_ofReal
  have hg : HasDerivAt (fun t : ℝ => (Real.exp (-t^2/2):ℂ)) (-(x:ℂ)*E) x := by
    have G := ((((hasDerivAt_id x).pow 2).neg).div_const 2).exp.ofReal_comp
    convert G using 1
    simp [E]
    ring
  have B := (hg.const_mul c).mul hxr
  have A := landau_partial_x ((landau_theta_smooth (a:=a) hL l).differentiable (by norm_num) (x,y))
  have F : (fun t : ℝ => torusTheta a L l t y) = fun t => c*(Real.exp (-t^2/2):ℂ)*H ((t:ℂ)-I*(y:ℂ)) :=
    funext (fun t=>landau_theta_hol_formula a L l t y)
  rw [F] at A
  have AA : landauDx (landauTheta a L l) (x,y)=_ := A.unique B
  rw [AA]
  unfold landauTheta
  rw [landau_theta_hol_formula]
  simp [d,E,c,H]
  ring

theorem landau_theta_Dy {a L : ℝ} (hL : 1≤L) (l : ℤ) (x y : ℝ) :
    landauDy (landauTheta a L l) (x,y) =
      landauThetaConstant L*(Real.exp (-x^2/2):ℂ)*
        (-I*deriv (landauHol a L l) ((x:ℂ)-I*(y:ℂ))) := by
  let H := landauHol a L l
  let c := landauThetaConstant L
  let d := deriv H ((x:ℂ)-I*(y:ℂ))
  let E := (Real.exp (-x^2/2):ℂ)
  have hD : Differentiable ℂ H := landau_hol_entire hL l
  have h := (hD ((x:ℂ)-I*(y:ℂ))).hasDerivAt
  have hy : HasDerivAt (fun t : ℂ => H ((x:ℂ)-I*t)) (-I*d) (y:ℂ) := by
    convert h.comp (y:ℂ) ((hasDerivAt_const (y:ℂ) (x:ℂ)).sub ((hasDerivAt_id (y:ℂ)).const_mul I)) using 1
    simp [d]
    ring
  have B := hy.comp_ofReal.const_mul (c*E)
  have A := landau_partial_y ((landau_theta_smooth (a:=a) hL l).differentiable (by norm_num) (x,y))
  have F : (fun t : ℝ => torusTheta a L l x t) = fun t : ℝ => c*E*H ((x:ℂ)-I*(t:ℂ)) :=
    funext (fun t=>landau_theta_hol_formula a L l x t)
  rw [F] at A
  exact A.unique B

theorem landau_theta_first_zero {a L : ℝ} (hL : 1≤L) (l : ℤ) (p : ℝ × ℝ) :
    landauResidual (landauTheta a L l) p=0 := by
  obtain ⟨x,y⟩:=p
  unfold landauResidual landauFirst magneticY
  rw [landau_theta_Dx hL,landau_theta_Dy hL]
  simp only [Prod.fst,Prod.snd]
  ring_nf
  rw [I_sq]
  ring

theorem landau_theta_graph_kernel {a L : ℝ} {M : ℕ}
    (hL : 1≤L) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L) (l : ℤ) :
      landauGraph L (landauTheta a L l) ∈ landauH1 L ∧
      landauGraphFirst (landauGraph L (landauTheta a L l))=0 := by
  have hf : ContDiff ℝ 2 (landauTheta a L l) := landau_theta_smooth (a:=a) hL l
  constructor
  · exact subset_closure ⟨_,hf,landau_theta_twisted hd hgrid l,rfl⟩
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [landau_graph_first_ae (L:=L) hf] with p hp
    exact hp.trans (landau_theta_first_zero hL l p)

#print axioms landau_theta_first_zero
#print axioms landau_theta_graph_kernel
end
end LLLCharge
