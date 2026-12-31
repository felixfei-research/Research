import CDBipMomentNoList

open Polynomial Filter
open scoped Topology
noncomputable section
namespace CDBipartite

abbrev MixedSlopePoly := Polynomial SlopePoly

def mixEval (t s e y z : ℝ) : MixedSlopePoly →+* ℝ :=
  (evalRingHom z).comp (mapRingHom (evalAll t s e y))

def mixLead (p : MixedSlopePoly) : Polynomial ℝ := slopeA p.trailingCoeff
def mixParity (p : MixedSlopePoly) : ℕ := slopeParity p.trailingCoeff

theorem mixLead_ne {p : MixedSlopePoly} (hp : p ≠ 0) : mixLead p ≠ 0 :=
  slopeA_ne_zero (trailingCoeff_nonzero_iff_nonzero.mpr hp)

theorem mixed_five_sign (p : MixedSlopePoly) (t : ℝ) (ht : (mixLead p).eval t ≠ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), s≠0 → ∀ᶠ e in 𝓝 (0:ℝ), 0<e →
      ∀ᶠ y in 𝓝 (0:ℝ), 0<y → ∀ᶠ z in 𝓝 (0:ℝ), 0<z →
        0 < mixEval t s e y z p * (s^mixParity p * (mixLead p).eval t) := by
  filter_upwards [cd_nested_sign p.trailingCoeff t ht] with s hs hsn
  filter_upwards [hs hsn] with e he hep
  filter_upwards [he hep] with y hy hyp
  have H := hy hyp
  rw [←evalAll_apply] at H
  have hnonzero : evalAll t s e y p.trailingCoeff ≠ 0 := by
    intro h; rw [h,zero_mul] at H; exact (lt_irrefl _ H)
  let Z := p.map (evalAll t s e y)
  have hZ := map_trailing_of_ne_zero (evalAll t s e y) p hnonzero
  have hZne : Z≠0 := trailingCoeff_nonzero_iff_nonzero.mp (hZ.2 ▸ hnonzero)
  filter_upwards [eventual_poly_sign Z hZne] with z hz hzp
  rcases hz with hz|hz
  · have hp : 0 < Z.eval z * (z^Z.natTrailingDegree * evalAll t s e y p.trailingCoeff) := by
      simpa [Z,hZ.2] using hz
    have hp' : 0 < Z.eval z * evalAll t s e y p.trailingCoeff := by
      have hq : 0 < z^Z.natTrailingDegree * (Z.eval z * evalAll t s e y p.trailingCoeff) := by
        nlinarith only [hp]
      exact pos_of_mul_pos_right hq (pow_pos hzp _).le
    change 0 < Z.eval z * (s^mixParity p * (mixLead p).eval t)
    rcases mul_pos_iff.mp hp' with hh|hh
    · exact mul_pos hh.1 (pos_of_mul_pos_right H hh.2.le)
    · exact mul_pos_of_neg_of_neg hh.1 (neg_of_mul_pos_right H hh.2.le)
  · exact (hzp.ne' hz).elim

#print axioms mixed_five_sign
end CDBipartite
