import EndoDomainConnected
noncomputable section
namespace EndoJordan
open Set Filter MeasureTheory
open scoped Topology

theorem tube_limit_exponent_above {D s C : ℝ} (hs : D<s) {T : ℝ→ℝ}
    (hT : Tendsto (fun e : ℝ => e^(D-2)*T e) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun e : ℝ => e^(s-2)*T e) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0<s-D := sub_pos.mpr hs
  have h : Tendsto (fun e : ℝ => e^(s-D)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).continuousAt (x:=0)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>](0:ℝ)≤𝓝 0)
  have H := h.mul hT
  rw [zero_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e (he : 0<e)
  rw [← mul_assoc,← Real.rpow_add he,show s-D+(D-2)=s-2 by ring]

theorem tube_limit_exponent_below {D s C : ℝ} (hs : s<D) (hC : 0<C) {T : ℝ→ℝ}
    (hT : Tendsto (fun e : ℝ => e^(D-2)*T e) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun e : ℝ => e^(s-2)*T e) (𝓝[>] 0) atTop := by
  have hp : 0<D-s := sub_pos.mpr hs
  have h : Tendsto (fun e : ℝ => e^(s-D)) (𝓝[>] 0) atTop := by
    apply ((tendsto_rpow_atTop hp).comp tendsto_inv_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with e (he : 0<e)
    change e⁻¹^(D-s) = e^(s-D)
    rw [Real.inv_rpow he.le,show s-D=-(D-s) by ring,Real.rpow_neg he.le]
  have H := hT.pos_mul_atTop hC h
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e (he : 0<e)
  rw [mul_comm _ (e^(s-D)),← mul_assoc,← Real.rpow_add he,show s-D+(D-2)=s-2 by ring]

def tubeExponent (T : ℝ→ℝ) : ℝ :=
  sInf {s : ℝ | Tendsto (fun e : ℝ => e^(s-2)*T e) (𝓝[>] 0) (𝓝 0)}

theorem tubeExponent_eq {D C : ℝ} (hC : 0<C) {T : ℝ→ℝ}
    (hT : Tendsto (fun e : ℝ => e^(D-2)*T e) (𝓝[>] 0) (𝓝 C)) :
    tubeExponent T=D := by
  let S := {s : ℝ | Tendsto (fun e : ℝ => e^(s-2)*T e) (𝓝[>] 0) (𝓝 0)}
  have hLb : ∀ s∈S, D≤s := by
    intro s hs
    by_contra! ht
    have H := tube_limit_exponent_below ht hC hT
    exact not_tendsto_nhds_of_tendsto_atTop H _ hs
  have hN : S.Nonempty :=
    ⟨D+1,tube_limit_exponent_above (by linarith) hT⟩
  have hb : BddBelow S := ⟨D,hLb⟩
  change sInf S=D
  apply le_antisymm
  · by_contra! H
    have hMid : D<(D+sInf S)/2 := by linarith
    have h := csInf_le hb (show (D+sInf S)/2∈S from tube_limit_exponent_above hMid hT)
    change D < sInf S at H
    linarith
  · exact le_csInf hN hLb

/-- The geometric half of the printed theorem, on the actual assembled rooms and
windows, independent of the epoch-type choices. No Dirichlet spectral transfer. -/
theorem printed_jordan_geometry {D : ℝ} (hD : 1<D) (hD₂ : D<2)
    (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    let Ω := assembledDomain D q A
    let C := tubeLimitConstant D
    let I := fun ε => (volume (innerTube Ω ε)).toReal
    let B := fun ε => (volume (fullBoundaryTube Ω ε)).toReal
    IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧
    JordanImage (frontier Ω) ∧
    dimH ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm '' frontier Ω)=1 ∧
    0<C ∧ Tendsto (fun ε : ℝ => ε^(D-2)*I ε) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun ε : ℝ => ε^(D-2)*B ε) (𝓝[>] 0) (𝓝 C) ∧
    tubeExponent I=D ∧ tubeExponent B=D := by
  let Ω := assembledDomain D q A
  have hC := tubeLimitConstant_pos hD hD₂
  have hI := actual_joined_inner_tube_limit hD hD₂ q hq A
  have hB := actual_full_boundary_tube_limit hD hD₂ q hq A
  have hK : IsCompact (closure Ω) := by
    rw [assembledDomain_closure hD hD₂ q hq A]
    exact actual_body_compact hD hD₂ q hq A
  exact ⟨isOpen_interior,actual_assembled_connected hD hD₂ q hq A,hK,
    actual_printed_boundary_is_jordan hD hD₂ q hq A,
    euclidean_actual_boundary_dim_one hD hD₂ q hq A,hC,hI,hB,
    tubeExponent_eq hC hI,tubeExponent_eq hC hB⟩

theorem jordan_geometry_all_D {D : ℝ} (hD : 1<D) (hD₂ : D<2) :
    ∃ q : ℕ, (D-1)/(2-D)<(q:ℝ) ∧ ∀ A : ℕ→Bool,
      let Ω := assembledDomain D q A
      let C := tubeLimitConstant D
      let I := fun ε => (volume (innerTube Ω ε)).toReal
      let B := fun ε => (volume (fullBoundaryTube Ω ε)).toReal
      IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ JordanImage (frontier Ω) ∧
      dimH ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm '' frontier Ω)=1 ∧
      0<C ∧ Tendsto (fun ε : ℝ => ε^(D-2)*I ε) (𝓝[>] 0) (𝓝 C) ∧
      Tendsto (fun ε : ℝ => ε^(D-2)*B ε) (𝓝[>] 0) (𝓝 C) ∧
      tubeExponent I=D ∧ tubeExponent B=D := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((D-1)/(2-D))
  exact ⟨q,hq,printed_jordan_geometry hD hD₂ q hq⟩

#print axioms jordan_geometry_all_D
end EndoJordan
