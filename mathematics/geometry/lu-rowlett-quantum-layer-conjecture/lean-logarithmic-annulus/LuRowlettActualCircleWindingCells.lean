import LuRowlettActualIntrinsicProjectionCharts
open Set Filter Metric Real Complex
open scoped Topology InnerProductSpace BigOperators
namespace LuRowlettLogPotential
noncomputable section

def windingEdge (a b:ℂ):ℝ:=Complex.arg (b/a)

theorem windingEdgeSmall (a b:ℂ) (ha:‖a‖=1) (h:‖b-a‖<1):
    |windingEdge a b|<Real.pi/2:=by
  have ha0:a≠0:=by intro he;rw [he,norm_zero] at ha;norm_num at ha
  have he:b/a-1=(b-a)/a:=by field_simp
  have hn:‖b/a-1‖<1:=by rw [he,norm_div,ha,div_one];exact h
  have hr:=Complex.abs_re_le_norm (b/a-1)
  have hr':|(b/a).re-1|<1:=by simpa only [Complex.sub_re,Complex.one_re] using hr.trans_lt hn
  have hp:0<(b/a).re:=by linarith [(abs_lt.mp hr').1]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp)

theorem windingEdgeExp (a b:ℂ) (ha:‖a‖=1) (hb:‖b‖=1):
    Complex.exp ((windingEdge a b:ℂ)*Complex.I)=b/a:=by
  have h:=Complex.norm_mul_exp_arg_mul_I (b/a)
  rw [norm_div,ha,hb,div_one,Complex.ofReal_one,one_mul] at h
  exact h

theorem shortRealPhaseZero (t:ℝ) (h:|t|<2*Real.pi)
    (he:Complex.exp ((t:ℂ)*Complex.I)=1):t=0:=by
  obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp he
  have hr:=congrArg Complex.im hn
  simp [Complex.mul_im,Complex.mul_re] at hr
  have hπ:0<Real.pi:=Real.pi_pos
  have h1:(n:ℝ)<1:=by
    by_contra! hh
    have h2:=mul_le_mul_of_nonneg_right hh (show 0≤2*Real.pi by positivity)
    linarith [(abs_lt.mp h).2]
  have h2:-1<(n:ℝ):=by
    by_contra! hh
    have h3:=mul_le_mul_of_nonneg_right hh (show 0≤2*Real.pi by positivity)
    linarith [(abs_lt.mp h).1]
  have hn0:n=0:=by
    have hi:n<1:=by exact_mod_cast h1
    have hlo:-1<n:=by exact_mod_cast h2
    omega
  rw [hn0] at hr
  simpa using hr

theorem windingCellFlat (a b c d:ℂ) (ha:‖a‖=1) (hb:‖b‖=1) (hc:‖c‖=1) (hd:‖d‖=1)
    (hab:‖b-a‖<1) (hbd:‖d-b‖<1) (hac:‖c-a‖<1) (hcd:‖d-c‖<1):
    windingEdge a b+windingEdge b d=windingEdge a c+windingEdge c d:=by
  have ha0:a≠0:=by intro he;rw [he,norm_zero] at ha;norm_num at ha
  have hb0:b≠0:=by intro he;rw [he,norm_zero] at hb;norm_num at hb
  have hc0:c≠0:=by intro he;rw [he,norm_zero] at hc;norm_num at hc
  have hd0:d≠0:=by intro he;rw [he,norm_zero] at hd;norm_num at hd
  have h1:=windingEdgeSmall a b ha hab
  have h2:=windingEdgeSmall b d hb hbd
  have h3:=windingEdgeSmall a c ha hac
  have h4:=windingEdgeSmall c d hc hcd
  apply sub_eq_zero.mp
  apply shortRealPhaseZero
  · rw [abs_lt] at h1 h2 h3 h4 ⊢
    constructor <;> linarith
  · push_cast
    rw [sub_mul,add_mul,add_mul,Complex.exp_sub,Complex.exp_add,Complex.exp_add,
      windingEdgeExp a b ha hb,windingEdgeExp b d hb hd,
      windingEdgeExp a c ha hc,windingEdgeExp c d hc hd]
    field_simp

#print axioms windingEdgeSmall
#print axioms shortRealPhaseZero
#print axioms windingCellFlat
end
end LuRowlettLogPotential
