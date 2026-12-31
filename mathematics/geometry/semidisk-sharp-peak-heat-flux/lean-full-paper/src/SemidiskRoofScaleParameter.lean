import SemidiskRoofScaleLocalize
import SemidiskScaledCurveLimit
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

theorem roof_scaled_parameter {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω)
    {e t:ℝ} (he:0<e) (ht:t∈Ioo e (1-e))
    (φ:Point→ℝ) (hφ:Continuous φ) {R:ℝ} (hR:0<R) (hS:tsupport φ⊆closedBall 0 R)
    {L:ℝ} (hL:0<L) (hLR:2*R<P.D*L) {r:ℝ} (hr:0<r) :
    let γ:ℝ→Point:=fun s=>coordLinear (actualRoofCurve P e s)
    let w:=actualRoofWeight ho hb hn hconv u hu P e
    (∫ s,w s*φ (r⁻¹•(γ s-γ t)))/r=
      ∫ x in Icc (-L) L,φ (scaledCurve γ t r x)*w (t+r*x) := by
  let γ:ℝ→Point:=fun s=>coordLinear (actualRoofCurve P e s)
  let w:=actualRoofWeight ho hb hn hconv u hu P e
  let F:ℝ→ℝ:=fun s=>w s*φ (r⁻¹•(γ s-γ t))
  let I:=Icc (t-r*L) (t+r*L)
  have hti:t∈roofTrim e:=Ioo_subset_Icc_self ht
  have hI:MeasurableSet I:=measurableSet_Icc
  have hEq:(∫ s,F s)=∫ s in I,F s := by
    rw [←integral_indicator hI]
    apply integral_congr_ae
    filter_upwards [actualRoofWeight_support_AE ho hb hn hconv u hu P he] with s hW
    by_cases hs:s∈I
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs]
      by_cases hsI:s∈roofTrim e
      · have h0:φ (r⁻¹•(γ s-γ t))=0:=by
          by_contra hNZ
          have H:=hS (subset_tsupport φ hNZ)
          rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←div_eq_inv_mul] at H
          have H1:‖γ s-γ t‖≤R*r:=(div_le_iff₀ hr).mp H
          have H2:=roof_spatial_abscissa_bound P hti hsI
          change P.D*dist s t≤2*dist (γ s) (γ t) at H2
          rw [dist_eq_norm,Real.norm_eq_abs,dist_eq_norm] at H2
          have H3:P.D*|s-t|≤2*(R*r):=H2.trans (by linarith)
          have H4:|s-t|<r*L:=by
            apply (lt_of_mul_lt_mul_left _ P.positive.le)
            have h:=mul_lt_mul_of_pos_right hLR hr
            nlinarith only [H3,h]
          exact hs ⟨by linarith [(abs_lt.mp H4).1],by linarith [(abs_lt.mp H4).2]⟩
        simp [F,h0]
      · simp [F,w,hW hsI]
  change (∫ s,F s)/r=_
  rw [hEq]
  have HE:=intervalIntegral.integral_comp_add_right (f:=F) (a:= -(r*L)) (b:=r*L) t
  have HM:=intervalIntegral.integral_comp_mul_left (f:=fun y=>F (y+t)) (a:= -L) (b:=L) hr.ne'
  have H:(∫ x in (-L)..L,F (t+r*x))=r⁻¹*(∫ x in (t-r*L)..(t+r*L),F x):=by
    rw [show (fun x:ℝ=>F (t+r*x))=(fun x=>F (r*x+t)) from by funext x;rw [add_comm t]]
    rw [HM,mul_neg,HE]
    simp only [smul_eq_mul,mul_neg,neg_mul,neg_add_eq_sub,add_comm (r*L) t]
  rw [show (∫ x in Icc (-L) L,φ (scaledCurve γ t r x)*w (t+r*x))=
      ∫ x in Icc (-L) L,F (t+r*x) from by
        apply integral_congr_ae;filter_upwards with x;unfold F scaledCurve;ring]
  change (∫ s in Icc (t-r*L) (t+r*L),F s)/r=∫ x in Icc (-L) L,F (t+r*x)
  rw [←restrict_Ioc_eq_restrict_Icc,←intervalIntegral.integral_of_le (by linarith [mul_pos hr hL] : t-r*L≤t+r*L),
    ←restrict_Ioc_eq_restrict_Icc,←intervalIntegral.integral_of_le (by linarith : -L≤L),H,div_eq_mul_inv,mul_comm]

#print axioms roof_scaled_parameter
end SemidiskPhysical
