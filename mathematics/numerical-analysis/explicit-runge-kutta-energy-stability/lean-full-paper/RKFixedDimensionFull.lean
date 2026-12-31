import RKFixedFieldIsometricTransport
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace NNReal
namespace RKFullPaper
open RKUniform
noncomputable section

def padIso (m n : ℕ) (hm : m≤n) : EuclideanSpace ℝ (Option (Fin n)) ≃ₗᵢ[ℝ]
    Pad (EuclideanSpace ℝ (Option (Fin m))) (EuclideanSpace ℝ (Fin (n-m))) := by
  have hc : Fintype.card (Option (Fin n)) = Fintype.card (Option (Fin m) ⊕ Fin (n-m)) := by simp; omega
  let e := Fintype.equivOfCardEq hc
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Option (Fin m) ⊕ Fin (n-m) => ℝ))

theorem one_fixed_actual_field_original {n} (A : Tableau n) (ho : SmoothClassicalOrder A 5)
    (L : ℝ≥0) (hL : 0<(L:ℝ)) :
    let H := EuclideanSpace ℝ (Option (Fin n))
    ∃ (u : H) (f : ℝ×H→H) (h : ℕ→ℝ),
      ‖u‖=1 ∧ ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ LipschitzWith L f ∧
      (∀ t x, ⟪x,f (t,x)⟫_ℝ≤0) ∧ f (0,u)=0 ∧
      (∀ k,0<h k) ∧ StrictAnti h ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ k, ‖u‖^2<‖step A 0 (h k) u (fun t x=>f (t,x))‖^2 := by
  let l : ℝ≥0 := L/2
  have hl : 0<(l:ℝ) := by dsimp [l]; positivity
  obtain ⟨m,hm,u,f,h,hu,hc,hcomp,hlip,hsem,hzero,hh,hanti,hlim,hg⟩ :=
    classical_five_one_fixed_semibounded_field A (smooth_order_five_implies_plane A ho) l hl
  obtain ⟨M,hM,hF⟩ := compact_field_norm_bound f hc.continuous hcomp
  let k : ℝ≥0 := L/(2*(⟨M,hM⟩+1))
  have hk : 0<(k:ℝ) := by dsimp [k]; positivity
  let K := EuclideanSpace ℝ (Fin (n-m))
  obtain ⟨b : K→ℝ,hbc,hbcomp,hb,hb0,hb1,hblip⟩ := scaled_bump_small_lipschitz (K:=K) k hk
  have hbudget : (l:ℝ)+(k:ℝ)*M≤L := by
    dsimp [l,k]
    push_cast
    have hD : 0<(2:ℝ)*(M+1) := by positivity
    have haux : (L:ℝ)/(2*(M+1))*M ≤ (L:ℝ)/2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hD]
      nlinarith [mul_nonneg (L.coe_nonneg) hM]
    linarith
  let g := padField f b
  have hgProp := pad_field_lipschitz f b l k M hlip hblip hM hF hb0 hb1 L hbudget
  have hgc := pad_field_smooth f b hc hbc
  have hgcomp := pad_field_compact f b hcomp hbcomp
  have hgsem := pad_field_semibounded f b hsem hb0
  let e := padIso m n hm
  let U := e.symm (embed u)
  let F := transportField e g
  have hprop := transport_properties e g L hgc hgcomp hgsem hgProp
  refine ⟨U,F,h,?_,hprop.1,hprop.2.1,hprop.2.2.2,hprop.2.2.1,?_,hh,hanti,hlim,?_⟩
  · simp [U,embed_norm,hu]
  · simp [F,transportField,U,g,padField,embed,embedLinear,hb,hzero]
  · intro j
    have hstep := transport_step A e 0 (h j) U g
    have hj := pad_step A 0 (h j) u f b hb
    have hnorm : ‖step A 0 (h j) U (fun t x=>F (t,x))‖ = ‖step A 0 (h j) u (fun t x=>f (t,x))‖ := by
      rw [← e.norm_map]
      change ‖e (step A 0 (h j) U (fun t x=>transportField e g (t,x)))‖ = _
      rw [hstep]
      simp only [U,e.apply_symm_apply]
      change ‖step A 0 (h j) (embed u) (fun t x=>padField f b (t,x))‖ = _
      rw [hj,embed_norm]
    rw [hnorm]
    simpa [U,embed_norm] using hg j

end
end RKFullPaper
#print axioms RKFullPaper.one_fixed_actual_field_original
