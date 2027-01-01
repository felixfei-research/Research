import RobinUniformPoincare
import RobinMeanZeroDecompose
import RobinSmallRobinAlgebra
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1200000
def physicalRatio (K : CenteredRegion dim) : ℝ :=
  (surfaceMeasure K).real univ/(BulkMeasure K.region.carrier).real univ
theorem physical_ratio_uniform (K : CenteredRegion dim) {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ball K.center r⊆K.region.carrier) (hRadius : ∀ z∈K.region.carrier,‖z-K.center‖≤R) :
    physicalRatio K≤2*uniformTraceA dim r R := by
  have H := uniform_trace_H1 K hr hR hb hRadius (constantH1 K.region) (1/2) (by norm_num) le_rfl
  simp_rw [constant_H1_partial,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,mul_zero,add_zero] at H
  change ‖H1Trace K (constantH1 K.region)‖^2≤_ *‖H1Mass K.region (constantH1 K.region)‖^2 at H
  rw [constant_trace_norm_sq,constant_H1_mass,constant_bulk_norm_sq] at H
  have hV : 0<(BulkMeasure K.region.carrier).real univ := by rw [←constant_bulk_norm_sq]; exact sq_pos_of_pos (constant_bulk_pos K.region)
  unfold physicalRatio
  apply (div_le_iff₀ hV).mpr
  linarith
theorem physical_ratio_nonnegative (K : CenteredRegion dim) : 0≤physicalRatio K := by
  unfold physicalRatio
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem uniform_transverse_small_beta (A : Region dim) {c : Point dim} {r R : ℝ}
    (hr : 0<r) (hR : 0≤R) (hRadiusA : ∀ z∈A.carrier,‖z-c‖≤R) :
    ∃ B C : ℝ,0<B ∧ 0≤C ∧ ∀ (K : CenteredRegion dim),K.center=c→K.region.carrier⊆A.carrier→
      ball c r⊆K.region.carrier→∀ β : ℝ,0≤β→β≤B→∀ u : H1 K.region,
      (β*physicalRatio K-C*β^2)*‖H1Mass K.region u‖^2≤robinActualQ K β u := by
  obtain ⟨P,hP,hPoin⟩:=uniform_convex_mean_zero_poincare A hr hR hRadiusA
  let a:=uniformTraceA dim r R
  let b:=uniformTraceB dim r R
  have ha : 0≤a := by dsimp [a,uniformTraceA]; positivity
  have hb : 0≤b := by dsimp [b,uniformTraceB]; positivity
  let L:=2*a
  let T:=L*P+b/2
  have hL : 0≤L:=by positivity
  have hT : 0≤T:=by dsimp [T]; positivity
  let B:=1/(2*(L*P+1))
  have hB : 0<B:=by dsimp [B]; positivity
  refine ⟨B,2*L*T,hB,by positivity,?_⟩
  intro K hc hKA hball β hβ hβB u
  have hRadius (z : Point dim) (hz : z∈K.region.carrier) : ‖z-K.center‖≤R := by rw [hc]; exact hRadiusA z (hKA hz)
  have hbK : ball K.center r⊆K.region.carrier := by rwa [hc]
  have hRatio : physicalRatio K≤L := physical_ratio_uniform K hr hR hbK hRadius
  let w:=H1Fluctuation K.region u
  let G:=∑ i : Fin dim,‖partialMap K.region.carrier i u.val‖^2
  let W:=‖H1Mass K.region w‖^2
  let V:=‖constantBulk K.region‖^2
  let S:=‖H1Trace K (constantH1 K.region)‖^2
  let m:=H1Mean K.region u
  let J:=⟪H1Trace K (constantH1 K.region),H1Trace K w⟫_ℝ
  have hG : 0≤G := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hW : 0≤W := sq_nonneg _
  have hV : 0<V:=sq_pos_of_pos (constant_bulk_pos K.region)
  have hS : 0≤S:=sq_nonneg _
  have hWg : W≤P*G := by
    have H := hPoin K.region hKA hball w (H1_fluctuation_mean_zero K.region u)
    change W≤_ at H
    simp_rw [show ∀ i : Fin dim,partialMap K.region.carrier i w.val=partialMap K.region.carrier i u.val from H1_fluctuation_partial K.region u] at H
    exact H
  have hTr : ‖H1Trace K w‖^2≤T*G := by
    have H := uniform_trace_H1 K hr hR hbK hRadius w (1/2) (by norm_num) le_rfl
    simp_rw [show ∀ i : Fin dim,partialMap K.region.carrier i w.val=partialMap K.region.carrier i u.val from H1_fluctuation_partial K.region u] at H
    change ‖H1Trace K w‖^2≤(a/(1/2))*W+(b*(1/2))*G at H
    have H' := mul_le_mul_of_nonneg_left hWg hL
    change ‖H1Trace K w‖^2≤(L*P+b/2)*G
    dsimp [L] at H'
    ring_nf at H H' ⊢
    linarith
  have hJ : J^2≤S*T*G := by
    have H := abs_real_inner_le_norm (H1Trace K (constantH1 K.region)) (H1Trace K w)
    have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs,mul_pow] at H'
    change J^2≤S*‖H1Trace K w‖^2 at H'
    exact H'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTr hS)
  have hratio : S/V=physicalRatio K := by
    unfold S V physicalRatio
    rw [constant_trace_norm_sq,constant_bulk_norm_sq]
  have hSmall : β*L*P≤1/2 := by
    have H := mul_le_mul_of_nonneg_right hβB (show 0≤L*P by positivity)
    have H' : B*(L*P)≤1/2 := by
      dsimp [B]
      rw [show 1/(2*(L*P+1))*(L*P)=(L*P)/(2*(L*P+1)) by ring]
      apply (div_le_iff₀ (show 0<2*(L*P+1) by positivity)).mpr
      ring_nf
      linarith
    nlinarith only [H,H']
  have H := transverse_small_robin_algebra (m:=m) hβ hV hS hW hG hT hP.le (show S/V≤L by rwa [hratio]) hWg hJ hSmall
  rw [hratio,←show ‖H1Mass K.region u‖^2=m^2*V+W from H1_fluctuation_mass_sq K.region u] at H
  have HT := H1_fluctuation_trace_sq K u
  change ‖H1Trace K u‖^2=m^2*S+2*m*J+‖H1Trace K w‖^2 at HT
  unfold robinActualQ
  change (β*physicalRatio K-2*L*T*β^2)*‖H1Mass K.region u‖^2≤G+β*‖H1Trace K u‖^2
  rw [HT]
  nlinarith only [H,mul_nonneg hβ (sq_nonneg ‖H1Trace K w‖)]
#print axioms physical_ratio_uniform
#print axioms physical_ratio_nonnegative
#print axioms uniform_transverse_small_beta
end RobinFull
