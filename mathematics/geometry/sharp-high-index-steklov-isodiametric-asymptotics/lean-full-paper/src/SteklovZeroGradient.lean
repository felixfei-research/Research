import SteklovGraphMollifyGap
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal Topology ContDiff
namespace SharpSteklov
set_option maxHeartbeats 3000000
def steklovConstantGraph (K : DiameterAlignedBody) (a : ℝ) : steklovH1 K :=
  ⟨steklovSmoothJet K (fun _=>a) contDiff_const,Submodule.le_topologicalClosure _ ⟨_,contDiff_const,rfl⟩⟩

theorem steklov_zero_grad_constant (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    (u : steklovH1 K) (h0 : steklovDxMap K u.val=0) (h1 : steklovDyMap K u.val=0) :
    ∃ a : ℝ,u=steklovConstantGraph K a := by
  let f:=steklovMassMap K u.val
  let hf:=Lp.memLp f
  have hWeak (i : Fin 2) : SteklovWeakPartial (interior K.carrier) f (fun _=>0) i := by
    intro φ hφ hφC hφD
    have H:=steklov_graph_weak K u i φ hφ hφC hφD
    have hD : steklovDerivMap K i u.val=0 := by
      fin_cases i
      · exact h0
      · exact h1
    rw [hD,steklov_bulk_pair_integral,steklov_bulk_pair_integral] at H
    have HE : (∫ z in interior K.carrier,φ z*(0:SteklovBulkL2 K) z)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 (steklovInteriorVolume K)] with z hz
      change ((0:SteklovBulkL2 K):Plane→ℝ) z=0 at hz
      change φ z*((0:SteklovBulkL2 K):Plane→ℝ) z=0
      rw [hz,mul_zero]
    rw [HE] at H
    simp only [zero_mul,integral_zero]
    simpa only [mul_comm] using H
  let s : ℝ:=1/2
  have hs : 0<s:=by norm_num [s]
  have hs1 : s<1:=by norm_num [s]
  obtain ⟨ε,hε,hMargin⟩:=steklov_dilation_ball_margin K hc hs hs1
  let M:=steklovMollFun K ε hε f
  let F:=M ∘ steklovDilation c s
  have hM : ContDiff ℝ 1 M := (steklov_mollFun_smooth K ε hε f).of_le (by norm_num)
  have hF : ContDiff ℝ 1 F:=hM.comp (by unfold steklovDilation;fun_prop)
  have Hpart (z : Plane) (hz : z∈K.carrier) (i : Fin 2) : steklovPartial i F z=0 := by
    rw [show steklovPartial i F z=s*steklovPartial i M (steklovDilation c s z) from steklov_dilation_partial hM c s i z]
    unfold M steklovMollFun
    rw [steklov_local_mollify_derivative isOpen_interior hf (MemLp.zero) i (hWeak i) ε hε (hMargin z hz)]
    have he : steklovMollify ε hε ((interior K.carrier).indicator (fun _=>0)) (steklovDilation c s z)=0 := by
      rw [steklov_mollify_reverse]
      simp [indicator_zero]
    change s*steklovMollify ε hε ((interior K.carrier).indicator (fun _=>0)) (steklovDilation c s z)=0
    rw [he,mul_zero]
  have Hfderiv (z : Plane) (hz : z∈K.carrier) : fderiv ℝ F z=0 := by
    ext t
    have E : t=euclideanX t • EuclideanSpace.single (0:Fin 2) (1:ℝ)+
      euclideanY t • EuclideanSpace.single (1:Fin 2) (1:ℝ) := by rw [←steklov_cart_basis,planeCart_reconstruct]
    conv_lhs => rw [E,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change euclideanX t*steklovPartial 0 F z+euclideanY t*steklovPartial 1 F z=0
    rw [Hpart z hz 0,Hpart z hz 1];ring
  have HL : LipschitzOnWith 0 F K.carrier := Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z _=>(hF.differentiable (by norm_num)).differentiableAt) (fun z hz=>by rw [Hfderiv z hz];simp) K.convex
  have Hconst (z : Plane) (hz : z∈K.carrier) : F z=F c := by
    have H := HL.dist_le_mul z hz c (interior_subset hc)
    simp only [NNReal.coe_zero,zero_mul,dist_le_zero] at H
    exact H
  let T:=steklovDilationOp K hc hs hs1
  have hD:=steklov_graph_dilation_gap K hc (show 1/2≤s from le_rfl) hs1 u
  have hG:=steklov_graph_mollify_gap K hc (show 1/2≤s from le_rfl) hs1 hε hMargin u
  have HD : f=T f := by
    rw [h0,h1] at hD
    have H : ‖f-T f‖^2≤0 := by simpa using hD
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (f-T f)]))
  have HG : T f=T (steklovMollOp K ε hε f) := by
    rw [h0,h1] at hG
    have H : ‖T f-T (steklovMollOp K ε hε f)‖^2≤0 := by simpa using hG
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (T f-T (steklovMollOp K ε hε f))]))
  refine ⟨F c,steklov_graph_mass_injective K ?_⟩
  change f=(steklov_bulk_cont_memLp K continuous_const).toLp (fun _=>F c)
  rw [HD,HG]
  change steklovDilationOpFun K hc hs hs1 ((steklov_bulk_cont_memLp K hM.continuous).toLp M)=_
  rw [steklov_dilation_op_actual]
  apply MemLp.toLp_congr
  filter_upwards [ae_restrict_mem (μ:=volume) isOpen_interior.measurableSet] with z hz
  exact Hconst z (interior_subset hz)
#print axioms steklov_zero_grad_constant
end SharpSteklov
