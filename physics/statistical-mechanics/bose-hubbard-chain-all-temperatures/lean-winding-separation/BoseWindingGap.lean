import BoseWindingPerron
import Mathlib.Analysis.Normed.Operator.Mul

open scoped Topology Matrix
open Filter Set WindingTilt
namespace BoseWinding

noncomputable def Z {L Q : ℕ} (β U μ J : ℝ) : ℝ :=
    (E β (H U μ J : M L Q)).trace

/-- Consequence of finite-dimensional Lie product and Schatten Hölder; independent
of occupation, hopping, volume, winding and all transfer assertions. -/
def FiniteTraceComparison : Prop := ∀ (L Q : ℕ) (β : ℝ)
    (B A : M L Q), 0 ≤ β → (1 - Bᵀ * B).PosSemidef →
    |(B * E β A).trace| ≤ (E β ((1/2 : ℝ) • (A + Aᵀ))).trace

theorem finite_charged_exponential
    (traceComparison : FiniteTraceComparison) {L Q : ℕ}
    {β U μ J A κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hsmall : J*(Real.cosh κ-1) ≤ 1)
    (hnonneg : 0 ≤ J*(Real.cosh κ-1))
    (hsmall' : A*J*(Real.cosh κ-1) ≤ κ/2)
    (hconv : ConvexOn ℝ univ (fun t => Real.log (Z (L:=L) (Q:=Q) β U μ t)))
    (hZ : ∀ t, 0 < Z (L:=L) (Q:=Q) β U μ t)
    (hv : 1 ≤ Z (L:=L) (Q:=Q) β U μ (J+1))
    (hu : Real.log (Z (L:=L) (Q:=Q) β U μ (J+2)) ≤ A*L)
    (x y : Fin L) (hx : x.val=0) (hy : y.val+1=L)
    (w : ℕ) (hw : 1 ≤ w) :
    |((boundary x y w : M L Q) * E β (H U μ J)).trace| ≤
      (Real.exp (κ*w)) * (Real.exp (-κ/2))^L * Z (L:=L) (Q:=Q) β U μ J := by
  have htr := traceComparison L Q β (boundary x y w) (tilted κ U μ J)
     hβ.le (boundary_contraction x y w)
  rw [actual_hermitian_part] at htr
  have logb := partition_log_bound (fun t => Real.log (Z (L:=L) (Q:=Q) β U μ t))
      hconv (Real.log_nonneg hv) hu hnonneg hsmall
  have hl : J + J*(Real.cosh κ-1) = J*Real.cosh κ := by ring
  rw [hl, ← Real.log_div (ne_of_gt (hZ _)) (ne_of_gt (hZ _))] at logb
  have hdiv := Real.exp_le_exp.mpr logb
  rw [Real.exp_log (div_pos (hZ _) (hZ _))] at hdiv
  have hlog := (div_le_iff₀ (hZ J)).mp hdiv
  have hG := actual_trace_tilt (L:=L) (Q:=Q) κ β U μ J x y w
  have hh : (x.val:ℤ)-y.val = -((L:ℤ)-1) := by omega
  rw [hh] at hG
  push_cast at hG
  rw [hG,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left htr (Real.exp_pos _).le).trans
  calc
    Real.exp (κ * (-(↑L-1)*↑w)) * (E β (H U μ (J*Real.cosh κ) : M L Q)).trace
      ≤ Real.exp (κ * (-(↑L-1)*↑w)) *
          (Real.exp (J*(Real.cosh κ-1)*(A*L))* Z (L:=L) (Q:=Q) β U μ J) :=
        mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (hZ _).le
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_right hsmall' (show 0≤(L:ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ w by exact_mod_cast hw)
        (show 0≤κ*(L:ℝ) by positivity)
      nlinarith only [h1,h2]

def endpointLeft (L : ℕ) (hL : 2 ≤ L) : Fin L := ⟨0,by omega⟩
def endpointRight (L : ℕ) (hL : 2 ≤ L) : Fin L := ⟨L-1,by omega⟩

/-- Unnormalized endpoint numerator at occupation cutoff, with actual orientation. -/
noncomputable def chargedZ (L Q : ℕ) (hL : 2 ≤ L) (β U μ J : ℝ) (w : ℤ) : ℝ :=
    let x := endpointLeft L hL
    let y := endpointRight L hL
    let B : M L Q := if w<0 then boundary y x w.natAbs else boundary x y w.natAbs
    (B * E β (H U μ J)).trace

/-- The exact finite-chain heat trace data feeding the transfer construction.
The ordinary volume estimate and partition convexity are separate from the
charged comparison, and the cutoff limits are trace limits (not estimates). -/
structure OpenTraceData (β U μ J : ℝ) (Zlim : ℕ → ℝ) (Nlim : ℤ → ℕ → ℝ) where
  A : ℝ
  A_nonneg : 0 ≤ A
  convex : ∀ L Q : ℕ, ConvexOn ℝ univ (fun t => Real.log (Z (L:=L) (Q:=Q) β U μ t))
  positive : ∀ L Q : ℕ, ∀ t, 0 < Z (L:=L) (Q:=Q) β U μ t
  vacuum : ∀ L Q : ℕ, 1 ≤ Z (L:=L) (Q:=Q) β U μ (J+1)
  volume : ∀ L Q : ℕ, Real.log (Z (L:=L) (Q:=Q) β U μ (J+2)) ≤ A*L
  uncharged_limit : ∀ L, 2 ≤ L →
      Tendsto (fun Q : ℕ => Z (L:=L) (Q:=Q) β U μ J) atTop (𝓝 (Zlim L))
  charged_limit : ∀ L (hL : 2 ≤ L) (w : ℤ),
      Tendsto (fun Q : ℕ => chargedZ L Q hL β U μ J w) atTop (𝓝 (Nlim w L))

/-- The positive-kernel Perron limits and original transfer trace representation supply these
nonzero coefficients. No bound between any two radii is supplied. The charged
original exponent is L-2; dividing by r^L incorporates its fixed factor r⁻². -/
structure OpenPerronData (Zlim : ℕ → ℝ) (Nlim : ℤ → ℕ → ℝ) (r : ℤ → ℝ) where
  r_pos : ∀ w, 0 < r w
  openPerron : ∃ c > (0:ℝ), Tendsto (fun L => Zlim L/(r 0)^L) atTop (𝓝 c)
  chargedPerron : ∀ w : ℤ, w ≠ 0 →
      ∃ c > (0:ℝ), Tendsto (fun L => Nlim w L/(r w)^L) atTop (𝓝 c)

/-- Section “Uniform separation of winding sectors”: one strictly positive tilt
works simultaneously for all nonzero winding numbers, from the actual finite
occupation Hamiltonians and boundary shift traces. -/
theorem winding_radius_separation
    (traceComparison : FiniteTraceComparison) {β U μ J : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ} {r : ℤ → ℝ}
    (openTrace : OpenTraceData β U μ J Zlim Nlim)
    (perron : OpenPerronData Zlim Nlim r) :
    ∃ κ > (0:ℝ), ∀ w : ℤ, w ≠ 0 → r w ≤ Real.exp (-κ/2) * r 0 := by
  obtain ⟨κ,hκ,hδ,hδ1,hδ2⟩ := choose_tilt (A:=openTrace.A) hJ
  refine ⟨κ,hκ,fun w hw => ?_⟩
  obtain ⟨c,hc,hn⟩ := perron.chargedPerron w hw
  obtain ⟨d,hd,hz⟩ := perron.openPerron
  apply perron_compare (perron.r_pos w) (perron.r_pos 0) (Real.exp_pos (-κ/2))
    (Real.exp_pos (κ*w.natAbs)) hc hd hn hz
  filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
  have hh : 1 ≤ w.natAbs := by omega
  have hfinite (Q : ℕ) : chargedZ L Q hL β U μ J w ≤
      Real.exp (κ*w.natAbs) * (Real.exp (-κ/2))^L * Z (L:=L) (Q:=Q) β U μ J := by
    let x := endpointLeft L hL
    let y := endpointRight L hL
    have hbound := finite_charged_exponential (L:=L) (Q:=Q) traceComparison hβ hκ hδ1 hδ hδ2
        (openTrace.convex _ _) (openTrace.positive _ _) (openTrace.vacuum _ _)
        (openTrace.volume _ _) x y rfl (show y.val+1=L by dsimp [y,endpointRight]; omega) w.natAbs hh
    apply le_trans _ hbound
    unfold chargedZ
    dsimp only
    split
    · rw [trace_reverse_charges]
      exact le_abs_self _
    · exact le_abs_self _
  exact le_of_tendsto_of_tendsto' (openTrace.charged_limit L hL w)
    (tendsto_const_nhds.mul (openTrace.uncharged_limit L hL)) hfinite

/-- Exact spatial-transfer outputs of the bond-history representation. In
particular the two boundary insertions consume two transfer steps, whereas the
empty-history open partition function uses all L steps. -/
structure BondHistoryPerronInterface
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Zlim : ℕ → ℝ) (Nlim : ℤ → ℕ → ℝ) (r : ℤ → ℝ) where
  K : ℤ → X →L[ℝ] X
  P : ℤ → X →L[ℝ] X
  e : X
  emptyReadout : X →L[ℝ] ℝ
  v : ℤ → X
  ell : ℤ → X →L[ℝ] ℝ
  r_pos : ∀ w, 0 < r w
  pow_limit : ∀ w, Tendsto (fun L : ℕ => ((r w)^L)⁻¹ • (K w)^L) atTop (𝓝 (P w))
  zero_overlap : 0 < emptyReadout (P 0 e)
  charged_overlap : ∀ w : ℤ, w ≠ 0 → 0 < ell w (P w (v w))
  open_identity : ∀ L : ℕ, 2 ≤ L → Zlim L = emptyReadout (((K 0)^L) e)
  charged_identity : ∀ L : ℕ, 2 ≤ L → ∀ w : ℤ, w ≠ 0 →
    Nlim w L = ell w (((K w)^(L-2)) (v w))

theorem sector_from_bond_history
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ} {r : ℤ → ℝ}
    (B : BondHistoryPerronInterface (X:=X) Zlim Nlim r) : OpenPerronData Zlim Nlim r := by
  refine ⟨B.r_pos,⟨_,B.zero_overlap,?_⟩,fun w hw => ?_⟩
  · have h :=
      (B.emptyReadout.continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ X B.e).continuous.tendsto _).comp (B.pow_limit 0))
    apply h.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
    simp [Function.comp_def, B.open_identity L hL,
      ContinuousLinearMap.apply_apply, map_smul, smul_eq_mul,div_eq_mul_inv,mul_comm]
  · refine ⟨((r w)^2)⁻¹ * B.ell w (B.P w (B.v w)), mul_pos (inv_pos.mpr (pow_pos (B.r_pos w) 2)) (B.charged_overlap w hw), ?_⟩
    have h :=
      ((B.ell w).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ X (B.v w)).continuous.tendsto _).comp
           ((B.pow_limit w).comp (tendsto_sub_atTop_nat 2)))
    have h' := tendsto_const_nhds.mul h
      (f := fun _ : ℕ => ((r w)^2)⁻¹)
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply,
      map_smul, smul_eq_mul, B.charged_identity L hL w hw, div_eq_mul_inv]
    have hpow : r w ^ L = r w ^ (L-2) * r w ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hL]
    rw [hpow, mul_inv]
    ring

theorem actual_uniform_winding_spectral_separation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (traceComparison : FiniteTraceComparison) {β U μ J : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ} {r : ℤ → ℝ}
    (openTrace : OpenTraceData β U μ J Zlim Nlim)
    (B : BondHistoryPerronInterface (X:=X) Zlim Nlim r) :
    ∃ κ > (0:ℝ), ∀ w : ℤ, w ≠ 0 → r w ≤ Real.exp (-κ/2) * r 0 :=
  winding_radius_separation traceComparison hβ hJ openTrace (sector_from_bond_history B)

end BoseWinding
#print axioms BoseWinding.actual_uniform_winding_spectral_separation
