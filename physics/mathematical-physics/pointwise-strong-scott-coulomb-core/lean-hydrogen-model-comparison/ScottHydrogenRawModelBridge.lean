import ScottHydrogenInnerModelInputs
import ScottHydrogenOuterModelBound

namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators InnerProductSpace
local notation "X" => Space 3
local notation "L" => Lp ℂ 2 (volume:Measure X)
set_option maxHeartbeats 900000

/-- Only the unnormalized local density comparison errors remain;
the model mass, center bounds and model Holder will be consequences. -/
structure RawScottB4Only {ι:Type*}(rho:X→ℝ)(model:ι→X→ℝ)(nucleus:ι→X)
    (Z ε κ δ A:ℝ):Prop where
  inner:∀ m p,dist p (nucleus m)≤ coreRadius Z ε→dist p (nucleus m)≤ innerRadius Z→
    let ℓ:=1+Z*dist p (nucleus m)
    let d:=scaledDensity rho p (1/Z)
    let e:=scaledDensity (model m) p (1/Z)
    IntegrableOn (fun x=>|d x-e x|) (ball (0:X) 4) ∧
    (∫ x in ball (0:X) 4,|d x-e x|)≤A*innerRawError Z ℓ κ δ
  outer:∀ m p,dist p (nucleus m)≤ coreRadius Z ε→innerRadius Z≤dist p (nucleus m)→
    let ℓ:=dist p (nucleus m)
    let d:=scaledDensity rho p (outerScale Z ℓ)
    let e:=scaledDensity (model m) p (outerScale Z ℓ) 0
    IntegrableOn (fun x=>|d x-e|) (ball (0:X) 4) ∧
    (∫ x in ball (0:X) 4,|d x-e|)≤A*outerError Z ℓ δ

/-- Exact physical outer center normalization. -/
theorem hydrogen_outer_physical_scale (d:X→ℝ)(Z a:ℝ)(R p:X):
    scaledDensity (hydrogenPhysicalModel d (a*Z) R) p (outerScale Z (dist p R)) 0=
      2*(outerScale Z ‖p-R‖*(a*Z))^3*d ((a*Z) • (p-R)):=by
  unfold scaledDensity hydrogenPhysicalModel
  simp only [smul_zero,add_zero,dist_eq_norm,mul_pow]
  ring

/-- Supply the exact raw model interface from the actual hydrogen
negative spectral family and classical pointwise two-sided profile.
There is no independent input for model center, mass, or Holder. -/
theorem raw_scott_model_inputs_from_hydrogen
    (u:ℕ→(actualHydrogenHamiltonian 1 (0:X)).domain)(μ:ℕ→ℝ)
    (hμ:∀ j,0≤μ j)(he:∀ j,actualHydrogenHamiltonian 1 0 (u j)=(-(μ j:ℂ)) • ((u j):L))
    (d:X→ℝ)(hs:∀ x,HasSum (fun j=>hydrogenEigenDensity (u j) x) (d x))
    {q c C:ℝ}(hq:0<q)(hc:0<c)(hC:0<C)
    (hd:∀ x,c*(1+‖x‖)^(-(3:ℝ)/2)≤d x ∧ d x≤C*(1+‖x‖)^(-(3:ℝ)/2)):
    ∃ c₀ C₀ B₀:ℝ,0<c₀ ∧ 0<C₀ ∧ 0<B₀ ∧ ∀ {ι:Type*}
      (R:ι→X)(α:ι→ℝ), (∀ j,q≤α j)→(∀ j,α j≤1)→
      ∀ (rho:X→ℝ){Z ε κ δ A:ℝ},1≤Z→
      RawScottB4Only rho (fun j=>hydrogenPhysicalModel d (α j*Z) (R j)) R Z ε κ δ A→
      RawScottModelInputs rho (fun j=>hydrogenPhysicalModel d (α j*Z) (R j)) R Z ε κ δ c₀ B₀ A C₀:=by
  obtain ⟨c₁,C₁,B₁,hc₁,hC₁,hB₁,hInner⟩:=hydrogen_inner_model_inputs u μ hμ he d hs hq hc hC hd
  let c₂:=2*c*(q^2/2)^((3:ℝ)/2)
  have hc₂:0<c₂:=by dsimp [c₂];positivity
  let V₄:ℝ:=(volume (ball (0:X) 4)).toReal
  have hV₄:0≤V₄:=ENNReal.toReal_nonneg
  let c₀:=min c₁ c₂
  let C₀:=C₁+2*C
  let B₀:=B₁+2*C*V₄
  have hc₀:0<c₀:=lt_min hc₁ hc₂
  have hC₀:0<C₀:=by dsimp [C₀];positivity
  have hB₀:0<B₀:=by dsimp [B₀];positivity
  refine ⟨c₀,C₀,B₀,hc₀,hC₀,hB₀,?_⟩
  intro ι R α hα hα1 rho Z ε κ δ A hZ raw
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hCC:C₁≤C₀:=by dsimp[C₀];linarith
  have hBB:B₁≤B₀:=by dsimp[B₀];nlinarith [mul_nonneg hC.le hV₄]
  constructor
  · intro m p hp hi
    let ℓ:=1+Z*dist p (R m)
    let e:=scaledDensity (hydrogenPhysicalModel d (α m*Z) (R m)) p (1/Z)
    have hℓ:0<ℓ:=by dsimp [ℓ];positivity
    have hPow:=Real.rpow_nonneg hℓ.le (-(3:ℝ)/2)
    have hNorm:1+‖Z • (p-R m)‖=ℓ:=by
      dsimp [ℓ];rw [norm_smul,Real.norm_of_nonneg hz.le,dist_eq_norm]
    have hh:=hInner (hα m) (hα1 m) (Z • (p-R m))
    dsimp only at hh
    rw [hNorm,←hydrogen_inner_physical_scale d hz (R m) p] at hh
    obtain ⟨hlo,hup,hH,hI,hM⟩:=hh
    have hEq:=congrFun (hydrogen_inner_physical_scale d (a:=α m) hz (R m) p)
    rw [←hEq 0] at hlo hup
    obtain ⟨hErrI,hErr⟩:=raw.inner m p hp hi
    refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hPow).trans hlo,
      hup.trans (mul_le_mul_of_nonneg_right hCC hPow),?_,hI,
      hM.trans (mul_le_mul_of_nonneg_right hBB hPow),hErrI,hErr⟩
    intro y hy
    have hh:=hH y hy
    rw [←hEq y,←hEq 0] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hPow) (Real.sqrt_nonneg _))
  · intro m p hp hlo
    let ℓ:=dist p (R m)
    let e:=scaledDensity (hydrogenPhysicalModel d (α m*Z) (R m)) p (outerScale Z ℓ) 0
    have hZℓ:1≤Z*‖p-R m‖:=by
      have hp1:1≤Z^((1:ℝ)/20):=by simpa using Real.rpow_le_rpow_of_exponent_le hZ (by norm_num: (0:ℝ)≤1/20)
      have heq:Z*innerRadius Z=Z^((1:ℝ)/20):=by
        unfold innerRadius
        calc
          Z*Z^(-1+(1:ℝ)/20)=Z^(1:ℝ)*Z^(-1+(1:ℝ)/20):=by rw [Real.rpow_one]
          _=Z^((1:ℝ)+(-1+1/20)):=(Real.rpow_add hz _ _).symm
          _=_:=by congr 1;ring
      rw [←dist_eq_norm]
      exact hp1.trans (heq ▸ mul_le_mul_of_nonneg_left hlo hz.le)
    have hh:=hydrogen_outer_model_center_bounds d hq (hα m) (hα1 m) hc hC hz hd (p-R m) hZℓ
    rw [←hydrogen_outer_physical_scale d Z (α m) (R m) p] at hh
    have hlo':c₀≤e:=(min_le_right _ _).trans hh.1
    have hup':e≤2*C:=hh.2
    have hM:IntegrableOn (fun _ :X=>e) (ball (0:X) 4) ∧
        (∫ _ in ball (0:X) 4,e)≤(2*C)*V₄:=
      hydrogen_cell_mass_budget _ measurable_const (fun _ _=>⟨hc₀.le.trans hlo',hup'⟩)
    obtain ⟨hErrI,hErr⟩:=raw.outer m p hp hlo
    exact ⟨hlo',hup'.trans (by dsimp [C₀];linarith),hM.1,
      hM.2.trans (by dsimp [B₀];linarith),hErrI,hErr⟩

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_outer_physical_scale
#print axioms ScottKinetic.raw_scott_model_inputs_from_hydrogen
