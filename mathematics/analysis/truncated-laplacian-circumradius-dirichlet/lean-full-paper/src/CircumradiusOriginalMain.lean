import CircumradiusActualDirichlet
import CircumradiusActualRectangles
import CircumradiusHausdorff
import CircumradiusReuleaux

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

theorem actual_circumcenter_unique (K : Set E) (hK : IsCompact K) (hN : K.Nonempty)
    (b c : E) (hb : ∀ d,enclosingRadiusAt K b≤enclosingRadiusAt K d)
    (hc : ∀ d,enclosingRadiusAt K c≤enclosingRadiusAt K d) :
    b=c := by
  let m := (1/2:ℝ) • (b+c)
  let R := enclosingRadiusAt K b
  have hRc : enclosingRadiusAt K c=R := le_antisymm (hc b) (hb c)
  obtain ⟨x,hx,hxm⟩ := enclosingRadiusAt_achieved K hK hN m
  have h1 : ‖x-b‖≤R := enclosingRadiusAt_upper K hK hN b x hx
  have h2 : ‖x-c‖≤R := hRc ▸ enclosingRadiusAt_upper K hK hN c x hx
  have h3 : R≤‖x-m‖ := (hb m).trans hxm.le
  have hSum : (x-b)+(x-c)=(2:ℝ) • (x-m) := by
    dsimp [m]
    rw [smul_sub,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,two_smul]
    abel
  have hDiff : (x-b)-(x-c)=c-b := by abel
  have hId := parallelogram_law_with_norm ℝ (x-b) (x-c)
  rw [hSum,hDiff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at hId
  have hR0 : 0≤R := (norm_nonneg _).trans h1
  have hsq1 := pow_le_pow_left₀ (norm_nonneg (x-b)) h1 2
  have hsq2 := pow_le_pow_left₀ (norm_nonneg (x-c)) h2 2
  have hsq3 := pow_le_pow_left₀ hR0 h3 2
  have hZero : ‖c-b‖^2=0 := by nlinarith only [hId,hsq1,hsq2,hsq3,sq_nonneg ‖c-b‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hZero))).symm

theorem original_circumradius_formula (Ω : Set E) (hΩ : IsOpen Ω)
    (hC : Convex ℝ Ω) (hB : Bornology.IsBounded Ω) (hN : Ω.Nonempty) :
    sSup (admissibleLargestHessianParameters Ω)=
      Real.pi^2/(4*(minimumEnclosingRadius (closure Ω))^2) := by
  obtain ⟨c,hc,hμ⟩ := largest_hessian_principal_eigenvalue_eq_circumradius Ω hΩ hC hB hN
  have hR := minimumEnclosingRadius_eq_of_minimizer _ hB.isCompact_closure
    (hN.mono subset_closure) c hc
  rw [hμ,hR]
  ring

def originalFixedDiameterEigenvalues (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (D : ℝ) : Set ℝ :=
  {μ | ∃ Ω : Set E, IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    Metric.diam Ω=D ∧ μ=sSup (admissibleLargestHessianParameters Ω)}

theorem original_fixed_diameter_minimum (D : ℝ) (hD : 0<D) :
    IsLeast (originalFixedDiameterEigenvalues E D) (diameterOptimalEigenvalue (Module.finrank ℝ E) D) := by
  obtain ⟨Ω,hΩ,hC,hB,hN,hDΩ,hOpt⟩ :=
    full_regular_simplex_interior_realizes_diameter_minimum (E:=E) D hD
  refine ⟨⟨Ω,hΩ,hC,hB,hN,hDΩ,hOpt.symm⟩,?_⟩
  rintro μ ⟨V,hV,hVC,hVB,hVN,hVD,rfl⟩
  have h := (largest_hessian_diameter_lower_and_simplex_iff V hV hVC hVB hVN (hVD.symm ▸ hD)).1
  simpa [hVD] using h

theorem original_diameter_minimizers_exact_regular_simplex
    (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (hB : Bornology.IsBounded Ω)
    (hN : Ω.Nonempty) (D : ℝ) (hD : 0<D) (hDΩ : Metric.diam Ω=D) :
    (sSup (admissibleLargestHessianParameters Ω)=diameterOptimalEigenvalue (Module.finrank ℝ E) D)
      ↔ ∃ v : Fin (Module.finrank ℝ E+1)→E, AffineIndependent ℝ v ∧
        (∀ i,v i∈closure Ω) ∧ simplexSide v D := by
  have h := (largest_hessian_diameter_lower_and_simplex_iff Ω hΩ hC hB hN (hDΩ.symm ▸ hD)).2
  simp only [hDΩ] at h
  constructor
  · intro hm
    obtain ⟨v,hv,hside⟩ := h.mp hm
    exact ⟨v,equidistant_simplex_affineIndependent v D hD hside,hv,hside⟩
  · rintro ⟨v,_,hv,hs⟩
    exact h.mpr ⟨v,hv,hs⟩

/-- Literal Theorem 2 with the critical value expressed by the generalized
positive-supersolution principal eigenvalue; no BGI existence premise. -/
theorem original_critical_dirichlet_characterization
    (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (hB : Bornology.IsBounded Ω)
    (hN : Ω.Nonempty) (c : E)
    (hMin : ∀ y,enclosingRadiusAt (closure Ω) c≤enclosingRadiusAt (closure Ω) y) :
    (∃ u : E→ℝ, ContinuousOn u (closure Ω) ∧ (∀ x∈Ω,0<u x) ∧
      (∀ x∈frontier Ω,u x=0) ∧
       LargestHessianViscositySolution Ω (sSup (admissibleLargestHessianParameters Ω)) u) ↔ c∈Ω := by
  have hμ := original_circumradius_formula Ω hΩ hC hB hN
  rw [minimumEnclosingRadius_eq_of_minimizer _ hB.isCompact_closure
    (hN.mono subset_closure) c hMin] at hμ
  have hEq : sSup (admissibleLargestHessianParameters Ω)=
      (Real.pi/(2*enclosingRadiusAt (closure Ω) c))^2 := by
    rw [hμ]
    ring
  rw [hEq]
  exact actual_critical_dirichlet_mode_iff_interior_circumcenter Ω hΩ hC hN hB.isCompact_closure c hMin

#print axioms actual_circumcenter_unique
#print axioms original_circumradius_formula
#print axioms original_fixed_diameter_minimum
#print axioms original_diameter_minimizers_exact_regular_simplex
#print axioms original_critical_dirichlet_characterization
end
end Circumradius
