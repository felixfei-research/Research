import RobinThinReflectionMass
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
theorem robin_Q_polarization {dim : ℕ} [Nontrivial (Point dim)] (K : CenteredRegion dim) (β : ℝ) (u v : H1 K.region) :
    robinActualQ K β (u+v)=robinActualQ K β u+2*robinBilinear K β u v+robinActualQ K β v := by
  unfold robinActualQ robinBilinear
  change (∑ i : Fin dim,‖partialMap K.region.carrier i (u.val+v.val)‖^2)+β*‖H1Trace K (u+v)‖^2=_
  simp only [map_add,norm_add_sq_real,Finset.sum_add_distrib,←Finset.mul_sum]
  ring
theorem thin_reflect_bilinear (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (β : ℝ)
    (u v : H1 (thinPhysicalRegion k D ε hD hε)) :
    robinBilinear (thinPhysicalCentered k D ε hD hε) β (thinReflectH1 k D ε hD hε u) (thinReflectH1 k D ε hD hε v)=
      robinBilinear (thinPhysicalCentered k D ε hD hε) β u v := by
  let K:=thinPhysicalCentered k D ε hD hε
  let T:=thinReflectH1 k D ε hD hε
  have H := thin_reflect_H1_Q k hD hε β (u+v)
  change robinActualQ K β (T (u+v))=robinActualQ K β (u+v) at H
  rw [map_add,robin_Q_polarization,robin_Q_polarization,thin_reflect_H1_Q k hD hε β u,thin_reflect_H1_Q k hD hε β v] at H
  linarith
theorem thin_reflect_weak_eigen (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) {β E : ℝ}
    {u : H1 (thinPhysicalRegion k D ε hD hε)}
    (hu : WeakRobinEigen (thinPhysicalCentered k D ε hD hε) β E u) :
    WeakRobinEigen (thinPhysicalCentered k D ε hD hε) β E (thinReflectH1 k D ε hD hε u) := by
  let K:=thinPhysicalCentered k D ε hD hε
  let T:=thinReflectH1 k D ε hD hε
  intro w
  have H:=thin_reflect_bilinear k hD hε β u (T w)
  change robinBilinear K β (T u) (T (T w))=robinBilinear K β u (T w) at H
  rw [thin_reflect_H1_involutive k hD hε w,hu (T w)] at H
  have H' := thin_reflect_mass_inner k hD hε u (T w)
  change ⟪H1Mass K.region (T u),H1Mass K.region (T (T w))⟫_ℝ=⟪H1Mass K.region u,H1Mass K.region (T w)⟫_ℝ at H'
  rw [thin_reflect_H1_involutive k hD hε w] at H'
  rw [←H'] at H
  exact H
#print axioms robin_Q_polarization
#print axioms thin_reflect_bilinear
#print axioms thin_reflect_weak_eigen
end RobinFull
