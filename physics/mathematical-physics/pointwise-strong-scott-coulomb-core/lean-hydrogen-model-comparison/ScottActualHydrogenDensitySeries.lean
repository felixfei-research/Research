import ScottActualHydrogenSelfadjoint
import ScottHydrogenInfiniteHolder

namespace ScottKinetic
noncomputable section
open ScottFourier ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
local notation "X" => Space 3
local notation "L" => Lp ℂ 2 (volume:Measure X)
local notation "B" => actualFreeKinetic (H:=ℂ) (d:=3)
local instance : InnerProductSpace ℝ ℂ:=InnerProductSpace.complexToReal
set_option maxHeartbeats 1100000

def hydrogenFreeDom {z:ℝ}{c:X}(u:(actualHydrogenHamiltonian z c).domain):(B).domain:=
  ⟨(u:L),u.property⟩

def hydrogenEigenDensity {z:ℝ}{c:X}(u:(actualHydrogenHamiltonian z c).domain)(x:X):ℝ:=
  ‖actualTagContinuousRep (hydrogenFreeDom u) x‖^2

theorem hydrogen_eigen_density_mass {z:ℝ}{c:X}(u:(actualHydrogenHamiltonian z c).domain):
    tagLocalMass (u:L)=∫ x in ball (0:X) 4,hydrogenEigenDensity u x:=by
  unfold tagLocalMass hydrogenEigenDensity
  apply integral_congr_ae
  have h:((u:L):X→ℂ)=ᵐ[volume] actualTagContinuousRep (hydrogenFreeDom u):=
    (actual_tag_continuous_rep (hydrogenFreeDom u)).2
  exact (h.filter_mono (ae_mono Measure.restrict_le_self)).mono (fun _ hx=>congrArg (fun v:ℂ=>‖v‖^2) hx)

theorem hydrogen_eigen_density_integrable {z:ℝ}{c:X}(u:(actualHydrogenHamiltonian z c).domain):
    IntegrableOn (hydrogenEigenDensity u) (ball (0:X) 4):=
  (((actual_tag_continuous_rep (hydrogenFreeDom u)).1.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:X) 4)).mono_set ball_subset_closedBall

/-- The genuine countable negative spectral family of the actual
one-body Coulomb operator has universal local density Hölder regularity.
The only series inputs are pointwise summability and integrability
of its density on B4 (supplied by the classical hydrogen density theorem).
No model-specific Holder hypothesis, eigenvalue spacing, or finite
rank bound is assumed. -/
theorem actual_hydrogen_series_local_holder:
    ∃ K:ℝ,0<K ∧ ∀ (z:ℝ),0≤z→z≤1→∀ (c:X)
      (u:ℕ→(actualHydrogenHamiltonian z c).domain)(μ:ℕ→ℝ),
      (∀ j,0≤μ j)→
      (∀ j,actualHydrogenHamiltonian z c (u j)=(-(μ j:ℂ)) • ((u j):L))→
      ∀ (d:X→ℝ), (∀ x,HasSum (fun j=>hydrogenEigenDensity (u j) x) (d x))→
      IntegrableOn d (ball (0:X) 4)→PhysicalDensityHolder d K:=by
  obtain ⟨D₁,D₂,L₁,L₂,h₁,h₂,hInf,hL₁,hL₂,hn,h₁B,h₂B,h₂S,hOne⟩:=actual_fixed_scott_cutoffs
  let Q:=max 1 (tagUniformForceCoeff 1 D₁ D₂ L₂)
  have hQ:0<Q:=zero_lt_one.trans_le (le_max_left _ _)
  let K:=spectralCellCoeff Q
  have hK:0<K:=spectralCellCoeff_pos hQ
  refine ⟨K,hK,?_⟩
  intro z hz hz1 c u μ hμ he d hs hd
  let m:=fun j=>tagLocalMass ((u j):L)
  apply infinite_density_holder_sum (fun j=>hydrogenEigenDensity (u j)) m d hK.le
    (fun j x=>sq_nonneg _) (fun j=>hydrogen_eigen_density_integrable (u j))
    (fun j=>hydrogen_eigen_density_mass (u j)) hs hd
  intro j
  have hE:=actual_hydrogen_eigen_ae z c (u j) (μ j) (he j)
  have hCell:=actual_negative_eigen_density_cell (hydrogenFreeDom (u j)) (μ j) (hμ j)
    (fun _ :Unit=>z) (fun _=>c) (fun _=>hz) hE
    scottOuterTagBump scottInnerTagBump h₁ h₂ (by norm_num:0≤(1:ℝ)) hL₁ hL₂ hn h₁B h₂B h₂S hOne
    (Or.inl (by simpa using hz1))
  have hh:=spectral_cell_density_holder _ hQ (tagLocalMass_nonneg ((u j):L)) hCell
  exact ⟨hh.1.2,hh.2⟩

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_eigen_density_mass
#print axioms ScottKinetic.hydrogen_eigen_density_integrable
#print axioms ScottKinetic.actual_hydrogen_series_local_holder
