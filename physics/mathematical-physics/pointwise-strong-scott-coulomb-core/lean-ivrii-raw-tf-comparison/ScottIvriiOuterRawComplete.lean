import ScottTFOuterModelPointwise

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 1000000

/-- Complete outer raw normalized L1 comparison, now a consequence
of the cited Ivrii first branch, actual TF Euler equation and
screening/chemical-potential bounds, and the classical hydrogenic
tail. No pre-assumed outer normalized B4 error. -/
theorem ivrii_outer_raw_complete {M:ℕ}
    (R:Fin M→X)(α:Fin M→ℝ)(rho tf d:X→ℝ)(ν:ℝ)
    {Z ε δ A B H T q:ℝ}
    (hZ:1≤Z)(hε:0<ε)(hδ:0≤δ)(hA:0<A)(hB:0≤B)(hH:0≤H)
    (hq:0<q)(hLarge:64≤Z^((1:ℝ)/20))(hTailLarge:T≤q*Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→Z^(-(1:ℝ)/3)≤dist (R i) (R j))
    (hSepCore:∀ i j,i≠j→2*coreRadius Z ε≤dist (R i) (R j))
    (ha:∀ j,q≤α j)(ha1:∀ j,α j≤1)(hTot:(∑ j,α j)≤1)
    (hRho:Measurable rho)(hTF:Measurable tf)
    (hScreen:∀ y,|tfScreen tf y|≤B*Z^((4:ℝ)/3))(hν:|ν|≤B*Z^((4:ℝ)/3))
    (hEuler:∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf ν y))
    (tail:HydrogenTailInput d H T)
    (data:IvriiOuterFirstBranchInput rho tf R Z δ A):
    ∀ m p,dist p (R m)≤coreRadius Z ε→innerRadius Z≤dist p (R m)→
      let ℓ:=dist p (R m)
      let s:=outerScale Z ℓ
      let f:=scaledDensity rho p s
      let h:=scaledDensity (hydrogenPhysicalModel d (α m*Z) (R m)) p s 0
      IntegrableOn (fun x=>|f x-h|) (ball (0:X) 4) ∧
      (∫ x in ball (0:X) 4,|f x-h|) ≤ ivriiOuterAdapterCoeff A B H*outerError Z ℓ δ:=by
  intro m p hhi hlo
  dsimp only
  let ℓ:=dist p (R m)
  let s:=outerScale Z ℓ
  let f:=scaledDensity rho p s
  let g:=scaledDensity tf p s
  let h:=scaledDensity (hydrogenPhysicalModel d (α m*Z) (R m)) p s 0
  let V:=tagFourVolume
  let L:=tfOuterWeylLip B
  let b₁:=(Z*ℓ)^(-(1:ℝ)/2)
  let b₂:=Z^((1:ℝ)/3)*ℓ
  let b₃:=(Z*ℓ)^(-1:ℝ)
  let w:=(outerSmall Z ℓ δ)^((1:ℝ)/3)
  let E:=L*(8*b₁+(2+2*B)*b₂)+2*H*b₃
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hℓ:0<ℓ:=(Real.rpow_pos_of_pos hz _).trans_le hlo
  have hb1:0≤b₁:=Real.rpow_nonneg (mul_nonneg hz.le hℓ.le) _
  have hb2:0≤b₂:=by dsimp [b₂];positivity
  have hb3:0≤b₃:=Real.rpow_nonneg (mul_nonneg hz.le hℓ.le) _
  have hw:0≤w:=by dsimp [w,outerSmall];positivity
  have hV:0≤V:=tag_four_volume_pos.le
  have hL:0≤L:=by dsimp [L,tfOuterWeylLip];exact mul_nonneg tf_weyl_coeff_pos.le (by positivity)
  have hBound:∀ x∈ball (0:X) 4,|g x-h|≤E:=by
    intro x hx
    exact tf_outer_model_pointwise R α tf d ν (Z:=Z) (ε:=ε) (B:=B) (H:=H) (T:=T) (q:=q)
      hZ hε hB hH hq hLarge hTailLarge hSep ha ha1 hTot hScreen hν hEuler tail m p hhi hlo x hx
  have hMeasG:Measurable g:=by
    dsimp [g,scaledDensity]
    exact measurable_const.mul (hTF.comp (measurable_const.add (measurable_const.smul measurable_id)))
  have ht : IntegrableOn (fun x=>|f x-g x|) (ball (0:X) 4) ∧
    (∫ x in ball (0:X) 4,|f x-g x|)≤A*(16*w+64*b₁) :=
      ivrii_outer_raw_tf_adapter rho tf R (Z:=Z) (ε:=ε) (δ:=δ) (A:=A) hZ hε hδ hA hLarge hSepCore hRho hTF data m p hhi hlo
  have hMeasF:Measurable f:=by dsimp [f,scaledDensity];exact measurable_const.mul (hRho.comp (measurable_const.add (measurable_const.smul measurable_id)))
  have hTriangle:=outer_cell_triangle f g h (A*(16*w+64*b₁)) E hMeasF hMeasG ht.1 ht.2 hBound
  refine ⟨hTriangle.1,hTriangle.2.trans ?_⟩
  have hError:outerError Z ℓ δ=2*w+b₁+b₂+b₃:=by
    unfold outerError
    rw [actual_outer_choice_eq hz hℓ]
  rw [hError]
  exact outer_raw_budget hA.le hB hH hL hV hw hb1 hb2 hb3

end
end ScottKinetic
#print axioms ScottKinetic.ivrii_outer_raw_complete
