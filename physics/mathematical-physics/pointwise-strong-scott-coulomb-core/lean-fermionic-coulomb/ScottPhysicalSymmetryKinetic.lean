import ScottPhysicalSymmetryUnitary

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate Topology LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
local notation "A" => actualFreeKinetic (H:=H) (d:=d)
set_option maxHeartbeats 1800000

/-- Actual unitary coordinate pullback with simultaneous unitary action on the
spin fiber. -/
def physicalSymmetryUnitary (e:Space d≃ₗᵢ[ℝ] Space d)(S:H≃ₗᵢ[ℂ] H):L≃ₗᵢ[ℂ] L:=
  (physicalOrthogonalUnitary e).trans (physicalSpinUnitary S)

theorem physical_symmetry_ae (e:Space d≃ₗᵢ[ℝ] Space d)(S:H≃ₗᵢ[ℂ] H)(u:L):
    physicalSymmetryUnitary e S u=ᵐ[volume] (fun x=>S (u (e x))):=by
  filter_upwards [physical_spin_unitary_ae S (physicalOrthogonalUnitary e u),
    physical_orthogonal_unitary_ae e u] with x h1 h2
  change physicalSpinUnitary S (physicalOrthogonalUnitary e u) x=_
  rw [h1,h2]

theorem physical_symmetry_fourier_commute (e:Space d≃ₗᵢ[ℝ] Space d)(S:H≃ₗᵢ[ℂ] H)(u:L):
    actualFourierUnitary (physicalSymmetryUnitary e S u)=physicalSymmetryUnitary e S (actualFourierUnitary u):=by
  change actualFourierUnitary (physicalSpinUnitary S (physicalOrthogonalUnitary e u))=
    physicalSpinUnitary S (physicalOrthogonalUnitary e (actualFourierUnitary u))
  rw [physical_spin_fourier_commute,physical_orthogonal_fourier_commute]

theorem physical_symmetry_domain (e:Space d≃ₗᵢ[ℝ] Space d)(S:H≃ₗᵢ[ℂ] H)(u:(A).domain):
    physicalSymmetryUnitary e S (u:L) ∈ (A).domain:=by
  let U:=physicalSymmetryUnitary e S
  let F:=actualFourierUnitary (H:=H) (d:=d)
  rw [actual_free_kinetic_domain,physical_symmetry_fourier_commute]
  have hm:MemLp (fun k=>kineticWeight k • F (u:L) k) 2 volume:=u.prop
  have h1:=hm.comp_measurePreserving e.measurePreserving
  have h2:=S.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' h1
  apply h2.ae_eq
  filter_upwards [physical_symmetry_ae e S (F (u:L))] with k hk
  change S (kineticWeight (e k) • F (u:L) (e k))=kineticWeight k • U (F (u:L)) k
  rw [hk,show kineticWeight (e k)=kineticWeight k by simp [kineticWeight]]
  exact S.toLinearEquiv.toLinearMap.map_smul_of_tower _ _

theorem physical_symmetry_free_commute (e:Space d≃ₗᵢ[ℝ] Space d)(S:H≃ₗᵢ[ℂ] H)(u:(A).domain):
    A ⟨physicalSymmetryUnitary e S (u:L),physical_symmetry_domain e S u⟩ =
      physicalSymmetryUnitary e S (A u):=by
  let U:=physicalSymmetryUnitary e S
  let F:=actualFourierUnitary (H:=H) (d:=d)
  let v:(A).domain:=⟨U (u:L),physical_symmetry_domain e S u⟩
  apply F.injective
  rw [physical_symmetry_fourier_commute]
  apply Lp.ext
  have h1:=actual_free_kinetic_fourier_graph v
  have h2:=e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (actual_free_kinetic_fourier_graph u)
  filter_upwards [h1,h2,physical_symmetry_ae e S (F (A u)),physical_symmetry_ae e S (F (u:L))] with k ha hb hc hd
  change F (A v) k=U (F (A u)) k
  rw [ha,hc]
  change F (A u) (e k)=kineticWeight (e k) • F (u:L) (e k) at hb
  rw [hb,show kineticWeight (e k)=kineticWeight k by simp [kineticWeight]]
  change kineticWeight k • F (U (u:L)) k=_
  rw [physical_symmetry_fourier_commute,hd]
  exact (S.toLinearEquiv.toLinearMap.map_smul_of_tower _ _).symm

end
end ScottKinetic
#print axioms ScottKinetic.physical_symmetry_ae
#print axioms ScottKinetic.physical_symmetry_fourier_commute
#print axioms ScottKinetic.physical_symmetry_domain
#print axioms ScottKinetic.physical_symmetry_free_commute
