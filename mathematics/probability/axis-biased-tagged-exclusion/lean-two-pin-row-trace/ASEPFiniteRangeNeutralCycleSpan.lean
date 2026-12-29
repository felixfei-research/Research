import ASEPFiniteRangeComplexSectorFiniteSum
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeNeutralCycleSpan {E:Type*} [AddCommGroup E] [Module ℝ E]
    (B:Submodule ℝ E) (L:Site→E) (h0:L 0=0)
    (hPair:∀a,L a+L (-a)∈B)
    (hTri:∀a b,L a+L b+L (-(a+b))∈B)
    (D:Finset Site) (q:Site→ℝ)
    (hx:∑a∈D,q a*(a.1:ℝ)=0) (hy:∑a∈D,q a*(a.2:ℝ)=0):
    ∑a∈D,q a • L a∈B:=by
  let Q:=B.mkQ
  have hAdd (a b:Site):Q (L (a+b))=Q (L a)+Q (L b):=by
    have H:=B.sub_mem (hTri a b) (hPair (a+b))
    have H' : L a+L b-L (a+b)∈B:=by
      convert H using 1 <;> abel
    have H0:Q (L a+L b-L (a+b))=0:=(Submodule.Quotient.mk_eq_zero B).mpr H'
    rw [map_sub,map_add] at H0
    exact (sub_eq_zero.mp H0).symm
  let F:Site→+E⧸B:={toFun:=fun a=>Q (L a),map_zero':=by rw [h0,map_zero],map_add':=hAdd}
  have hcoord(a:Site):a=a.1 • ((1,0):Site)+a.2 • ((0,1):Site):=by ext <;> simp
  have hF(a:Site):Q (L a)=(a.1:ℝ) • Q (L (1,0))+(a.2:ℝ) • Q (L (0,1)):=by
    change F a=_
    conv_lhs=>rw [hcoord a]
    rw [map_add,map_zsmul,map_zsmul,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    rfl
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change Q (∑a∈D,q a • L a)=0
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun a ha=>show Q (q a • L a)=
    (q a*(a.1:ℝ)) • Q (L (1,0))+(q a*(a.2:ℝ)) • Q (L (0,1)) by
    rw [map_smul,hF a,smul_add,smul_smul,smul_smul])]
  rw [Finset.sum_add_distrib,←Finset.sum_smul,←Finset.sum_smul,hx,hy,zero_smul,zero_smul,add_zero]

#print axioms asepFiniteRangeNeutralCycleSpan
end
end ASEPTwoPin
