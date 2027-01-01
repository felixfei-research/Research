import RobinThinReflectionEigen
import RobinActualTopRayleigh
import RobinActualRayleighMode
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 1000000
theorem robin_first_nonnegative_eigen {dim : ℕ} [Nontrivial (Point dim)] (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) :
    ∃ u : H1 K.region, u≠0 ∧ WeakRobinEigen K β (robinEigenvalue K β 0) u ∧
      ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤H1Mass K.region u z := by
  let P:=robinEigenPrefix K β 1
  let i : Fin 1:=0
  let μ:=P.μ i
  have hμ : 0<μ:=P.pos i
  have hMax (x : RobinEnergySpace K β) : ‖robinEnergyMass K β x‖^2≤μ*‖x‖^2 :=
    P.maximal i x (fun j hj=>False.elim (by omega))
  let x:=P.v i
  have hx : endoGram (robinEnergyMass K β) x=μ•x := P.eigen i
  obtain ⟨y,hyAbs,hyRay⟩:=robin_abs_rayleigh K hβ hμ hMax x (robin_gram_rayleigh K hβ hμ x hx)
  have hyEig:=robin_rayleigh_mode K hμ hMax y hyRay
  let u:=(robinEnergyEquiv K β).symm y
  have hy0 : y≠0 := by
    intro H
    have Hx : robinEnergyMass K β x=0 := by
      have Hm := congrArg norm hyAbs
      rw [H,map_zero,norm_zero,absLp_norm] at Hm
      exact norm_eq_zero.mp Hm.symm
    have he := (robin_energy_mass_injective K β) (Hx.trans (map_zero _).symm)
    have hnorm:=P.orthonormal.norm_eq_one i
    change ‖x‖=1 at hnorm
    rw [he,norm_zero] at hnorm
    norm_num at hnorm
  have hU : u≠0 := by
    intro H
    exact hy0 ((robinEnergyEquiv K β).symm.injective (H.trans (map_zero _).symm))
  have hEig : WeakRobinEigen K β (robinEigenvalue K β 0) u := by
    intro w
    exact robin_gram_weak_equation K hβ y hμ hyEig w
  refine ⟨u,hU,hEig,?_⟩
  change ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤robinEnergyMass K β y z
  rw [hyAbs]
  filter_upwards [absLp_ae _ (robinEnergyMass K β x)] with z hz
  rw [hz]
  exact abs_nonneg _
theorem weak_robin_eigen_add {dim : ℕ} [Nontrivial (Point dim)] (K : CenteredRegion dim) {β E : ℝ}
    {u v : H1 K.region} (hu : WeakRobinEigen K β E u) (hv : WeakRobinEigen K β E v) :
    WeakRobinEigen K β E (u+v) := by
  intro w
  unfold robinBilinear
  change (∑ i : Fin dim,⟪partialMap K.region.carrier i (u.val+v.val),partialMap K.region.carrier i w.val⟫_ℝ)+β*⟪H1Trace K (u+v),H1Trace K w⟫_ℝ=_
  simp_rw [map_add,inner_add_left,Finset.sum_add_distrib]
  have H1:=hu w
  have H2:=hv w
  unfold robinBilinear at H1 H2
  linarith
theorem weak_robin_eigen_smul {dim : ℕ} [Nontrivial (Point dim)] (K : CenteredRegion dim) {β E : ℝ}
    {u : H1 K.region} (hu : WeakRobinEigen K β E u) (c : ℝ) :
    WeakRobinEigen K β E (c•u) := by
  intro w
  unfold robinBilinear
  change (∑ i : Fin dim,⟪partialMap K.region.carrier i (c•u.val),partialMap K.region.carrier i w.val⟫_ℝ)+β*⟪H1Trace K (c•u),H1Trace K w⟫_ℝ=_
  simp_rw [map_smul,real_inner_smul_left,←Finset.mul_sum]
  have H:=hu w
  unfold robinBilinear at H
  calc
    _=c*((∑ i : Fin dim,⟪partialMap K.region.carrier i u.val,partialMap K.region.carrier i w.val⟫_ℝ)+β*⟪H1Trace K u,H1Trace K w⟫_ℝ) := by ring
    _=_ := by rw [H]; ring
theorem thin_normalized_even_ground (k : ℕ) {D ε β : ℝ} (hD : 0<D) (hε : 0<ε) (hβ : 0≤β) :
    ∃ u : H1 (thinPhysicalRegion k D ε hD hε),
      ‖H1Mass _ u‖=1 ∧ WeakRobinEigen (thinPhysicalCentered k D ε hD hε) β (robinEigenvalue (thinPhysicalCentered k D ε hD hε) β 0) u ∧
      thinReflectH1 k D ε hD hε u=u := by
  let K:=thinPhysicalCentered k D ε hD hε
  let T : H1 K.region→L[ℝ]H1 K.region:=thinReflectH1 k D ε hD hε
  obtain ⟨v,hv0,hv,hpos⟩:=robin_first_nonnegative_eigen K hβ
  let w:=v+T v
  have hw : WeakRobinEigen K β (robinEigenvalue K β 0) w :=
    weak_robin_eigen_add K hv (thin_reflect_weak_eigen k hD hε hv)
  have hTw : T w=w := by
    dsimp [w]
    have ht : T (T v)=v:=thin_reflect_H1_involutive k hD hε v
    rw [map_add,ht]
    exact add_comm _ _
  have hposT : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤H1Mass K.region (T v) z := by
    have H:=(thin_reflection_bulk k D ε hD hε).quasiMeasurePreserving.ae hpos
    filter_upwards [H,thin_reflect_H1_mass_ae k hD hε v] with z hz he
    change H1Mass K.region (T v) z=H1Mass K.region v (thinPhysicalReflection k z) at he
    rw [he]
    exact hz
  have hwM : H1Mass K.region w≠0 := by
    intro H
    have H0:= (Lp.eq_zero_iff_ae_eq_zero.mp H)
    have HE : H1Mass K.region v=0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [hpos,hposT,H0,Lp.coeFn_add (H1Mass K.region v) (H1Mass K.region (T v))] with z h1 h2 h3 h4
      change H1Mass K.region (v+T v) z=0 at h3
      rw [map_add,h4,Pi.add_apply] at h3
      change H1Mass K.region v z=0
      linarith
    exact hv0 ((actual_H1_mass_injective K.region) (HE.trans (map_zero _).symm))
  let c:=‖H1Mass K.region w‖⁻¹
  have hc : 0<c:=inv_pos.mpr (norm_pos_iff.mpr hwM)
  refine ⟨c•w,?_,weak_robin_eigen_smul K hw c,?_⟩
  · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwM)
  · change T (c•w)=c•w
    rw [map_smul,hTw]
#print axioms robin_first_nonnegative_eigen
#print axioms weak_robin_eigen_add
#print axioms weak_robin_eigen_smul
#print axioms thin_normalized_even_ground
end RobinFull
