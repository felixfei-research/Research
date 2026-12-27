import ScottPhysicalScottWithHydrogen

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 700000

def ivriiInnerRadius (Z ℓ:ℝ):ℝ:=(1+Z*ℓ+4)/Z

/-- A physical B4 cell is either inside the O(Z^-1) nucleus ball,
or in the outer half of its associated nucleus ball. These are the
two actual Corollary 1.4 cases of Ivrii arXiv:1908.05478v6. -/
theorem ivrii_inner_cell_geometry {Z:ℝ}(hZ:0<Z)(p R:X):
    let ℓ:=dist p R
    let a:=ivriiInnerRadius Z ℓ
    0<a ∧ Z⁻¹≤a ∧ ball p (4/Z)⊆ball R a ∧
    ((a≤18/Z) ∨ ball p (4/Z)⊆ball R a \ ball R (a/2)):=by
  intro ℓ a
  have hℓ:0≤ℓ:=dist_nonneg
  have he:a=ℓ+5/Z:=by dsimp [a,ivriiInnerRadius];field_simp [hZ.ne'];ring
  have ha:0<a:=by rw [he];positivity
  have hlo:Z⁻¹≤a:=by rw [he,←one_div];have hh:1/Z≤5/Z:=div_le_div_of_nonneg_right (by norm_num) hZ.le;linarith
  refine ⟨ha,hlo,?_,?_⟩
  · intro x hx
    have H:=dist_triangle x p R
    change dist x p<4/Z at hx
    change dist x R<a
    rw [he]
    have hh:4/Z<5/Z:=div_lt_div_of_pos_right (by norm_num) hZ
    linarith
  · by_cases hSmall:Z*ℓ≤13
    · left;rw [he]
      have hR:ℓ≤13/Z:=(le_div_iff₀ hZ).2 (by nlinarith only [hSmall])
      have hE:13/Z+5/Z=18/Z:=by ring
      linarith
    · right
      intro x hx
      change dist x p<4/Z at hx
      have H:=dist_triangle x p R
      have hH:=dist_triangle p x R
      rw [dist_comm p x] at hH
      have hR:13/Z<ℓ:=(div_lt_iff₀ hZ).2 (by nlinarith only [lt_of_not_ge hSmall])
      have hU:4/Z<5/Z:=div_lt_div_of_pos_right (by norm_num) hZ
      refine ⟨?_,?_⟩
      · change dist x R<a
        rw [he]
        linarith
      · change ¬dist x R<a/2
        rw [he]
        have hAux:13/Z= (4/Z)*2+5/Z:=by ring
        linarith

/-- Inner radius complies with the original Ivrii nuclear-region
upper scale for explicitly sufficiently large Z. -/
theorem ivrii_inner_radius_budget {Z ℓ κ:ℝ}(hZ:1≤Z)(hℓ:0≤ℓ)
    (hInner:ℓ≤ innerRadius Z)(hκ:κ≤(1:ℝ)/100)(hLarge:10≤Z^((11:ℝ)/25)):
    ivriiInnerRadius Z ℓ≤Z^(-(1:ℝ)/2-κ):=by
  have hz:0<Z:=zero_lt_one.trans_le hZ
  obtain ⟨hL,hLen⟩:=inner_cell_length_bound hZ hℓ hInner
  let L:=1+Z*ℓ
  have hL1:1≤L:=by dsimp [L];nlinarith
  have hA:ivriiInnerRadius Z ℓ≤5*L/Z:=by
    unfold ivriiInnerRadius
    apply div_le_div_of_nonneg_right _ hz.le
    dsimp [L]
    nlinarith
  calc
    _≤5*L/Z:=hA
    _≤10*Z^((1:ℝ)/20)/Z:=div_le_div_of_nonneg_right (by nlinarith [hLen]) hz.le
    _≤Z^((11:ℝ)/25)*Z^((1:ℝ)/20)/Z:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hz.le _)) hz.le
    _=Z^(-(51:ℝ)/100):=by
      rw [←Real.rpow_add hz]
      calc
        _=Z^((11:ℝ)/25+1/20)/Z^(1:ℝ):=by rw [Real.rpow_one]
        _=Z^((11:ℝ)/25+1/20-1):=by rw [Real.rpow_sub hz]
        _=_:=by congr 1;ring
    _≤_:=Real.rpow_le_rpow_of_exponent_le hZ (by linarith)

end
end ScottKinetic
#print axioms ScottKinetic.ivrii_inner_cell_geometry
#print axioms ScottKinetic.ivrii_inner_radius_budget
