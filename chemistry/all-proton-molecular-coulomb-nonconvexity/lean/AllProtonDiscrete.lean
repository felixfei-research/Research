import Std

namespace AllProton

abbrev Site := Fin 6
def xs : Site → Int := fun i => [ -7, 7, 17, -17, 0, 0 ][i.val]!
def ys : Site → Int := fun i => [ 0, 0, 0, 0, 1, -1 ][i.val]!
def siteEnergy : Site → Int := fun i =>
  [ -21665, -21665, -14109, -14109, -19934, -19934 ][i.val]!
def distanceNumerator (i j : Site) : Nat :=
  ((xs i-xs j)^2 + 51*(ys i-ys j)^2).toNat
def reciprocalLower (n : Nat) : Nat := match n with
  | 100 => 10000 | 196 => 7142 | 204 => 7001
  | 340 => 5423 | 576 => 4166 | 1156 => 2941 | _ => 0

def sites : List Site := List.ofFn id
def selected (m : Nat) : List Site := sites.filter (fun i => m.testBit i.val)
def pairs (S : List Site) : List (Site × Site) :=
  S.flatMap (fun i => (S.filter (fun j => i.val < j.val)).map (fun j => (i,j)))
def lower (S : List Site) : Int :=
  (S.map siteEnergy).sum + ((pairs S).map (fun ij =>
    (reciprocalLower (distanceNumerator ij.1 ij.2) : Int))).sum
def upper (S : List Site) : Int := lower S + (pairs S).length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem all_six_site_pair_brackets :
    (pairs sites).all (fun ij =>
      let n := distanceNumerator ij.1 ij.2
      let k := reciprocalLower n
      decide (0 < k ∧ k*k*n ≤ 10000000000 ∧ 10000000000 < (k+1)*(k+1)*n)) = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem all_triples_lower_bound :
    (List.range 64).all (fun m =>
      decide ((selected m).length = 3 → -36131 ≤ lower (selected m))) = true := by
  decide

theorem exhibited_triple_hits_integer_lower_bound :
    (List.range 64).any (fun m =>
      decide ((selected m).length = 3 ∧ lower (selected m) = -36131)) = true := by
  decide

theorem pair_and_quad_witnesses :
    upper (selected 3) = -36187 ∧ upper (selected 60) = -36446 := by
  decide

theorem scaled_strict_margin_after_site_shift :
    ((2*(-36131 : Int) - (-36187) - (-36446))*100) - 12*11 = 36968 ∧
    0 < ((2*(-36131 : Int) - (-36187) - (-36446))*100) - 12*11 := by
  decide

theorem every_triple_mask_lower (m : Nat) (hm : m < 64)
    (hthree : (selected m).length = 3) : -36131 ≤ lower (selected m) :=
  (of_decide_eq_true ((List.all_eq_true.mp all_triples_lower_bound) m
    (List.mem_range.mpr hm))) hthree

theorem witness_cardinalities :
    (selected 3).length = 2 ∧ (selected 60).length = 4 := by decide

/-- The six-site energy comparisons, in units of 10⁻⁶, imply a strict
midpoint defect for any three energies obeying the certified enclosures.
The terms 2·11, 3·11, and 4·11 budget the independent site shifts for each charge sector. -/
theorem midpoint_gap_of_certified_enclosures (E₂ E₃ E₄ : Int)
    (h₂ : E₂ ≤ 100 * (-36187) + 2 * 11)
    (h₃ : 100 * (-36131) - 3 * 11 ≤ E₃)
    (h₄ : E₄ ≤ 100 * (-36446) + 4 * 11) :
    36968 ≤ 2 * E₃ - E₂ - E₄ := by
  omega

#print axioms midpoint_gap_of_certified_enclosures
#print axioms every_triple_mask_lower
#print axioms witness_cardinalities
#print axioms all_six_site_pair_brackets
#print axioms all_triples_lower_bound
#print axioms exhibited_triple_hits_integer_lower_bound
#print axioms pair_and_quad_witnesses
#print axioms scaled_strict_margin_after_site_shift

end AllProton
