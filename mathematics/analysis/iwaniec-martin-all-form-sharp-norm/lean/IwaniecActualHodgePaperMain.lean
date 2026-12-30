import IwaniecActualHodgeCanonicalEndpoints
/-! Full sharp strong-Lp Euclidean Hodge reflection theorem. The ambient
dimension is m+2, the complex and real exterior coefficient spaces are
the actual finite Euclidean direct sums over all subsets, and the fixed
degrees are actual pointwise degree submodules of their Lp spaces.
The canonical operators agree with the independently constructed L2
Fourier multiplier on Schwartz functions and at intersections. No
analytic realization, potential, density, multiplier, or sharp-bound
hypothesis is an input. The theorem follows the higher-form extension
announced by Agazzi et al. after their planar theorem, as in the manuscript. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin

theorem actual_Iwaniec_Martin_original_paper_main (m:ℕ) (r:ℝ≥0∞) [Fact (1≤r)]
    (hr:1<r) (hrt:r≠⊤) :
    ActualHodgeAgreement r (actualHodgeLpCanonical m r hr hrt) ∧
    ‖actualHodgeLpCanonical m r hr hrt‖=max (r.toReal-1) (1/(r.toReal-1)) ∧
    ‖actualCanonicalRealCoefficient m r hr hrt‖=max (r.toReal-1) (1/(r.toReal-1)) ∧
    (∀ k:ℕ,k≤m+2→
      ‖actualCanonicalComplexDegree m r hr hrt k‖=
        (if k=0∨k=m+2 then 1 else max (r.toReal-1) (1/(r.toReal-1))) ∧
      ‖actualCanonicalRealCoefficientDegree m r hr hrt k‖=
        (if k=0∨k=m+2 then 1 else max (r.toReal-1) (1/(r.toReal-1)))) ∧
    (∀ f:actualComplexDegreeLp (n:=m+1) r 0,actualCanonicalComplexDegree m r hr hrt 0 f= -f) ∧
    (∀ f:actualComplexDegreeLp (n:=m+1) r (m+2),actualCanonicalComplexDegree m r hr hrt (m+2) f=f) ∧
    (∀ f:actualRealCoefficientDegreeLp (n:=m+1) r 0,actualCanonicalRealCoefficientDegree m r hr hrt 0 f= -f) ∧
    (∀ f:actualRealCoefficientDegreeLp (n:=m+1) r (m+2),actualCanonicalRealCoefficientDegree m r hr hrt (m+2) f=f) := by
  exact ⟨actual_Hodge_canonical_agreement m r hr hrt,actual_Hodge_canonical_sharp m r hr hrt,
    actual_Hodge_real_coefficient_full_norm m r hr hrt,fun k hk=>
      ⟨actual_Hodge_canonical_complex_degree_norm m r hr hrt k hk,
       actual_Hodge_real_coefficient_degree_norm m r hr hrt k hk⟩,
    actual_Hodge_canonical_complex_degree_zero m r hr hrt,
    actual_Hodge_canonical_complex_degree_top m r hr hrt,
    actual_Hodge_canonical_real_coefficient_degree_zero m r hr hrt,
    actual_Hodge_canonical_real_coefficient_degree_top m r hr hrt⟩

theorem actual_Iwaniec_Martin_original_real_exponent_norms (m:ℕ) (p:ℝ) (hp:1<p) :
    let r:=ENNReal.ofReal p
    letI : Fact (1≤r):=⟨(ENNReal.one_lt_ofReal.mpr hp).le⟩
    let hr:1<r:=ENNReal.one_lt_ofReal.mpr hp
    let hrt:r≠⊤:=ENNReal.ofReal_ne_top
    ‖actualHodgeLpCanonical m r hr hrt‖=max (p-1) (1/(p-1)) ∧
    ‖actualCanonicalRealCoefficient m r hr hrt‖=max (p-1) (1/(p-1)) ∧
    ∀ k:ℕ,k≤m+2→
      ‖actualCanonicalComplexDegree m r hr hrt k‖=(if k=0∨k=m+2 then 1 else max (p-1) (1/(p-1))) ∧
      ‖actualCanonicalRealCoefficientDegree m r hr hrt k‖=(if k=0∨k=m+2 then 1 else max (p-1) (1/(p-1))) := by
  dsimp only
  letI : Fact (1≤ENNReal.ofReal p):=⟨(ENNReal.one_lt_ofReal.mpr hp).le⟩
  obtain ⟨_,hC,hR,hD,_,_,_,_⟩:=actual_Iwaniec_Martin_original_paper_main m (ENNReal.ofReal p)
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith:0≤p)] at hC hR hD
  exact ⟨hC,hR,hD⟩

#print axioms IwaniecMartin.actual_Iwaniec_Martin_original_paper_main
#print axioms IwaniecMartin.actual_Iwaniec_Martin_original_real_exponent_norms
#print axioms IwaniecMartin.actual_Hodge_canonical_L2_original_fourier_action
#print axioms IwaniecMartin.actual_Hodge_canonical_intersection
#print axioms IwaniecMartin.actual_Hodge_real_coefficient_embed_action
#print axioms IwaniecMartin.actual_Hodge_real_degree_embedding_action
end IwaniecMartin
