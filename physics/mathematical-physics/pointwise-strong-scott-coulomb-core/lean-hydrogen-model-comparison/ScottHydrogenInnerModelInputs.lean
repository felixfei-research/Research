import ScottHydrogenModelCellBounds

namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators InnerProductSpace
local notation "X" => Space 3
local notation "L" => Lp ℂ 2 (volume:Measure X)
set_option maxHeartbeats 850000

/-- Physical hydrogenic spin-summed model at charge z and nucleus R. -/
def hydrogenPhysicalModel (d:X→ℝ)(z:ℝ)(R:X)(x:X):ℝ:=2*z^3*d (z • (x-R))

theorem hydrogen_inner_physical_scale (d:X→ℝ){Z a:ℝ}(hZ:0<Z)(R p:X):
    scaledDensity (hydrogenPhysicalModel d (a*Z) R) p (1/Z)=
      fun x=>2*hydrogenCellScale d a (Z • (p-R)) x:=by
  funext x
  unfold scaledDensity hydrogenPhysicalModel hydrogenCellScale
  have he:(a*Z) • (p+(1/Z) • x-R)=a • (x+Z • (p-R)):=by
    have hA:p+(1/Z) • x-R=(p-R)+(1/Z) • x:=by abel
    rw [hA,smul_add,smul_smul,smul_add,smul_smul]
    have E:(a*Z)*(1/Z)=a:=by field_simp [hZ.ne']
    rw [E,add_comm]
  rw [he]
  field_simp [hZ.ne']

/-- The inner model's center, B4 mass and actual Holder bound are
derived from the true negative spectral family and classical
two-sided hydrogen density profile, uniformly in all translations
and charge fractions in [q,1]. -/
theorem hydrogen_inner_model_inputs
    (u:ℕ→(actualHydrogenHamiltonian 1 (0:X)).domain)(μ:ℕ→ℝ)
    (hμ:∀ j,0≤μ j)(he:∀ j,actualHydrogenHamiltonian 1 0 (u j)=(-(μ j:ℂ)) • ((u j):L))
    (d:X→ℝ)(hs:∀ x,HasSum (fun j=>hydrogenEigenDensity (u j) x) (d x))
    {q c C:ℝ}(hq:0<q)(hc:0<c)(hC:0<C)
    (hd:∀ x,c*(1+‖x‖)^(-(3:ℝ)/2)≤d x ∧ d x≤C*(1+‖x‖)^(-(3:ℝ)/2)):
    ∃ c₁ C₁ B:ℝ,0<c₁ ∧ 0<C₁ ∧ 0<B ∧ ∀ {a:ℝ},q≤a→a≤1→∀ b:X,
      let ℓ:=1+‖b‖
      let e:=fun x=>2*hydrogenCellScale d a b x
      c₁*ℓ^(-(3:ℝ)/2)≤e 0 ∧ e 0≤C₁*ℓ^(-(3:ℝ)/2) ∧
      (∀ y∈ball (0:X) 1,|e y-e 0|≤C₁*ℓ^(-(3:ℝ)/2)*Real.sqrt (dist y 0)) ∧
      IntegrableOn e (ball (0:X) 4) ∧ (∫ x in ball (0:X) 4,e x)≤B*ℓ^(-(3:ℝ)/2):=by
  obtain ⟨K,hK,hHolder⟩:=actual_hydrogen_scaled_series_holder
  let B₀:=C*(q/5)^(-(3:ℝ)/2)
  let v₄:ℝ:=(volume (ball (0:X) 4)).toReal
  have hB₀:0<B₀:=mul_pos hC (Real.rpow_pos_of_pos (by positivity) _)
  have hv₄:0<v₄:=ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  let B:=2*B₀*v₄
  let C₁:=2*B₀+K*B
  let c₁:=2*c*q^3
  have hB:0<B:=by dsimp [B];positivity
  have hC₁:0<C₁:=by dsimp [C₁];positivity
  have hc₁:0<c₁:=by dsimp [c₁];positivity
  refine ⟨c₁,C₁,B,hc₁,hC₁,hB,?_⟩
  intro a hqa ha1 b
  dsimp only
  let ℓ:=1+‖b‖
  let g:=hydrogenCellScale d a b
  let e:=fun x:X=>2*g x
  have hℓ:0<ℓ:=by dsimp [ℓ];positivity
  have hPow:0≤ℓ^(-(3:ℝ)/2):=Real.rpow_nonneg hℓ.le _
  have hProf:=hydrogen_cell_profile d hq hqa ha1 hc hC hd b
  have hMeas:Measurable d:=hydrogen_density_series_measurable u d hs
  have hgM:Measurable g:=by
    unfold g hydrogenCellScale
    exact measurable_const.mul (hMeas.comp (measurable_const.smul (measurable_id.add_const b)))
  have hMass:=hydrogen_cell_mass_budget g hgM hProf.2
  have hI:IntegrableOn e (ball (0:X) 4):=hMass.1.const_mul _
  have hM:(∫ x in ball (0:X) 4,e x)≤B*ℓ^(-(3:ℝ)/2):=by
    unfold e
    rw [integral_const_mul]
    calc
      _≤2*((B₀*ℓ^(-(3:ℝ)/2))*v₄):=mul_le_mul_of_nonneg_left hMass.2 (by norm_num)
      _=_:=by dsimp [B];ring
  have hH:PhysicalDensityHolder e K:=by
    have h:=hHolder u μ hμ he d hs (hq.trans_le hqa) ha1 b hMass.1
    convert h using 1
    funext x
    dsimp [e,g,hydrogenCellScale]
    ring
  have hW:=physical_density_holder_budget e hK.le hH hM
  have hKC:K*B≤C₁:=by dsimp [C₁];linarith
  refine ⟨?_,?_,?_,hI,hM⟩
  · change c₁*ℓ^(-(3:ℝ)/2)≤2*g 0
    dsimp [c₁]
    nlinarith [mul_le_mul_of_nonneg_left hProf.1 (by norm_num:0≤(2:ℝ))]
  · change e 0≤C₁*ℓ^(-(3:ℝ)/2)
    exact hW.1.2.trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hKC hPow)
  · intro y hy
    change |e y-e 0|≤C₁*ℓ^(-(3:ℝ)/2)*Real.sqrt (dist y 0)
    exact (hW.2 y hy).trans (mul_le_mul_of_nonneg_right
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hKC hPow) (Real.sqrt_nonneg _))

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_inner_physical_scale
#print axioms ScottKinetic.hydrogen_inner_model_inputs
