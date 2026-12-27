import ScottHydrogenContinuousScale

namespace ScottKinetic
noncomputable section
open ScottFourier ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
local notation "X" => Space 3
local notation "L" => Lp ℂ 2 (volume:Measure X)
set_option maxHeartbeats 800000

theorem hydrogen_density_series_measurable {z:ℝ}{c:X}
    (u:ℕ→(actualHydrogenHamiltonian z c).domain)(d:X→ℝ)
    (hs:∀ x,HasSum (fun j=>hydrogenEigenDensity (u j) x) (d x)):
    Measurable d:=by
  apply measurable_of_tendsto_metrizable (f:=fun N x=>∑ j∈Finset.range N,hydrogenEigenDensity (u j) x)
  · intro N
    exact Finset.measurable_sum _ (fun j _=>((actual_tag_continuous_rep (hydrogenFreeDom (u j))).1.norm.pow 2).measurable)
  · exact tendsto_pi_nhds.mpr (fun x=>(hs x).tendsto_sum_nat)

theorem local_holder_density_const_mul (d:X→ℝ){K a:ℝ}(ha:0≤a)
    (h:PhysicalDensityHolder d K):PhysicalDensityHolder (fun x=>a*d x) K:=by
  unfold PhysicalDensityHolder at *
  rw [integral_const_mul]
  refine ⟨⟨mul_nonneg ha h.1.1,?_⟩,?_⟩
  · calc
      _≤a*(K*∫ x in ball (0:X) 4,d x):=mul_le_mul_of_nonneg_left h.1.2 ha
      _=_:=by ring
  · intro y hy
    rw [←mul_sub,abs_mul,abs_of_nonneg ha]
    calc
      _≤a*(K*(∫ x in ball (0:X) 4,d x)*Real.sqrt (dist y 0)):=mul_le_mul_of_nonneg_left (h.2 y hy) ha
      _=_:=by ring

/-- Exact translated and charge-dilated hydrogen density, including
spin multiplicity two, inherits the mass-based model Hölder estimate.
The coefficient is uniform in all positive charge fractions <=1. -/
theorem actual_hydrogen_scaled_series_holder:
    ∃ K:ℝ,0<K ∧ ∀ (u:ℕ→(actualHydrogenHamiltonian 1 (0:X)).domain)(μ:ℕ→ℝ),
      (∀ j,0≤μ j)→(∀ j,actualHydrogenHamiltonian 1 0 (u j)=(-(μ j:ℂ)) • ((u j):L))→
      ∀ (d:X→ℝ), (∀ x,HasSum (fun j=>hydrogenEigenDensity (u j) x) (d x))→
      ∀ {a:ℝ},0<a→a≤1→∀ b:X,
      IntegrableOn (fun x=>a^3*d (a • (x+b))) (ball (0:X) 4)→
      PhysicalDensityHolder (fun x=>2*a^3*d (a • (x+b))) K:=by
  obtain ⟨K,hK,h⟩:=actual_hydrogen_series_local_holder
  refine ⟨K,hK,?_⟩
  intro u μ hμ he d hs a ha ha1 b hi
  let c:=hydrogenScaledCenter a (-b) (0:X)
  have hc:c= -b:=by simp [c,hydrogenScaledCenter]
  let H:=actualHydrogenHamiltonian (a*1) c
  have hex(j:ℕ):∃ v:H.domain,(v:L)=affineL2Unitary ha (-b) ((u j):L) ∧
    H v=(-(↑(a^2*μ j):ℂ)) • (v:L):=actual_hydrogen_affine_eigen 1 0 ha (-b) (μ j) (u j) (he j)
  choose v hv hve using hex
  let ds:=fun x:X=>a^3*d (a • (x+b))
  have hsum:∀ x,HasSum (fun j=>hydrogenEigenDensity (v j) x) (ds x):=by
    intro x
    have hs':HasSum (fun j=>a^3*hydrogenEigenDensity (u j) (a • (x+b))) (ds x):=
      (hs (a • (x+b))).mul_left _
    convert hs' using 1
    funext j
    rw [hydrogen_eigen_density_affine ha (-b) (u j) (v j) (hv j)]
    simp [affineCoordinate, sub_eq_add_neg]
  have Hh:=h (a*1) (by positivity) (by simpa using ha1) c v (fun j=>a^2*μ j)
    (fun j=>mul_nonneg (sq_nonneg _) (hμ j)) hve ds hsum hi
  have H2:=local_holder_density_const_mul ds (show 0≤(2:ℝ) by norm_num) Hh
  convert H2 using 1
  funext x
  dsimp [ds]
  ring

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_density_series_measurable
#print axioms ScottKinetic.actual_hydrogen_scaled_series_holder
