import SemidiskMollifyUniform
import SemidiskSlabPolynomial
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem mollKernel_support (ε:ℝ) (hε:0<ε) : Function.support (mollKernel ε hε)⊆ball 0 ε := by
  rw [mollKernel,ContDiffBump.support_normed_eq]
  exact subset_rfl

theorem moll_support_near {Ω:Set Point} (ho:IsOpen Ω) (u:H10 Ω) (ε:ℝ) (hε:0<ε) (x:Point)
    (hx:mollify ε hε (mass Ω u) x≠0) : ∃ y∈Ω,dist x y<ε := by
  by_contra! H
  apply hx
  rw [mollify,smoothConvolution_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [mass_support Ω ho.measurableSet u] with y hy
  by_cases h:y∈Ω
  · have hh:mollKernel ε hε (x-y)=0 := by
      by_contra hh
      have hs:=mollKernel_support ε hε hh
      rw [mem_ball,dist_zero_right] at hs
      exact (not_lt_of_ge (H y h)) (by rwa [dist_eq_norm])
    rw [hh,mul_zero];rfl
  · rw [hy h,zero_mul];rfl

theorem moll_support_compact {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (u:H10 Ω) (ε:ℝ) (hε:0<ε) :
    HasCompactSupport (mollify ε hε (mass Ω u)) := by
  obtain ⟨R,hR⟩:=hb.subset_closedBall (0:Point)
  apply (isCompact_closedBall (0:Point) (R+ε)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  obtain ⟨y,hy,hxy⟩:=moll_support_near ho u ε hε x hx
  have h:=hR hy
  rw [mem_closedBall] at h ⊢
  exact (dist_triangle x y 0).trans (by linarith)

theorem moll_support_slab {Ω:Set Point} (ho:IsOpen Ω) (u:H10 Ω) (ε:ℝ) (hε:0<ε)
    (L:Point→L[ℝ]ℝ) (hL:‖L‖=1) (p:Point) (D:ℝ)
    (hs:∀ y∈Ω,0<affineCoord L p y ∧ affineCoord L p y<D)
    (z:Point) (hz:mollify ε hε (mass Ω u) z≠0):
    -ε<affineCoord L p z ∧ affineCoord L p z<D+ε := by
  obtain ⟨y,hy,hzy⟩:=moll_support_near ho u ε hε z hz
  have H:=L.le_opNorm (z-y)
  rw [hL,one_mul,←dist_eq_norm,Real.norm_eq_abs] at H
  have hA:affineCoord L p z-affineCoord L p y=L (z-y) := by
    unfold affineCoord
    rw [←map_sub]
    congr 1
    abel
  rw [←hA] at H
  obtain ⟨h1,h2⟩:=abs_le.mp H
  exact ⟨by linarith [(hs y hy).1],by linarith [(hs y hy).2]⟩

#print axioms moll_support_near
#print axioms moll_support_compact
#print axioms moll_support_slab
end SemidiskPhysical
