import ScottOuterCellTriangle
namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 800000
/-- Uniform actual TF-to-hydrogen center approximation, with the
physical scale and exact classical spinless tail. -/
theorem tf_outer_model_pointwise {M:ℕ}
    (R:Fin M→X)(α:Fin M→ℝ)(tf d:X→ℝ)(ν:ℝ)
    {Z ε B H T q:ℝ}
    (hZ:1≤Z)(hε:0<ε)(hB:0≤B)(hH:0≤H)
    (hq:0<q)(hLarge:64≤Z^((1:ℝ)/20))(hTailLarge:T≤q*Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→Z^(-(1:ℝ)/3)≤dist (R i) (R j))
    (ha:∀ j,q≤α j)(ha1:∀ j,α j≤1)(hTot:(∑ j,α j)≤1)
    (hScreen:∀ y,|tfScreen tf y|≤B*Z^((4:ℝ)/3))(hν:|ν|≤B*Z^((4:ℝ)/3))
    (hEuler:∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf ν y))
    (tail:HydrogenTailInput d H T):
    ∀ m p,dist p (R m)≤coreRadius Z ε→innerRadius Z≤dist p (R m)→
      let ℓ:=dist p (R m)
      let s:=outerScale Z ℓ
      let g:=scaledDensity tf p s
      let h:=scaledDensity (hydrogenPhysicalModel d (α m*Z) (R m)) p s 0
      ∀ x∈ball (0:X) 4,|g x-h|≤
        tfOuterWeylLip B*(8*(Z*ℓ)^(-(1:ℝ)/2)+(2+2*B)*(Z^((1:ℝ)/3)*ℓ))+2*H*(Z*ℓ)^(-1:ℝ):=by
  intro m p hhi hlo
  dsimp only
  let ℓ:=dist p (R m)
  let s:=outerScale Z ℓ
  let g:=scaledDensity tf p s
  let h:=scaledDensity (hydrogenPhysicalModel d (α m*Z) (R m)) p s 0
  let a:=α m
  let c:=tfWeylCoeff*a^((3:ℝ)/2)
  let L:=tfOuterWeylLip B
  let b₁:=(Z*ℓ)^(-(1:ℝ)/2)
  let b₂:=Z^((1:ℝ)/3)*ℓ
  let b₃:=(Z*ℓ)^(-1:ℝ)
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hℓ:0<ℓ:=(Real.rpow_pos_of_pos hz _).trans_le hlo
  have hs:0<s:=Real.sqrt_pos.mpr (div_pos hℓ hz)
  have ha0:0<a:=hq.trans_le (ha m)
  have hT:Z^((1:ℝ)/20)≤Z*ℓ:=by
    have I:=mul_le_mul_of_nonneg_left hlo hz.le
    unfold innerRadius at I
    have E:Z*Z^(-1+(1:ℝ)/20)=Z^((1:ℝ)/20):=by
      calc
        _=Z^(1:ℝ)*Z^(-1+(1:ℝ)/20):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hz];congr 1;ring
    rw [E] at I
    exact I
  have hTail:T≤a*(Z*‖p-R m‖):=by
    rw [←dist_eq_norm]
    exact hTailLarge.trans ((mul_le_mul_of_nonneg_left hT hq.le).trans
      (mul_le_mul_of_nonneg_right (ha m) (by positivity)))
  have hTailP:=hydrogen_outer_tail_center d hH hz ha0 tail (p-R m)
    (by rw [←dist_eq_norm];exact hℓ) hTail
  rw [←hydrogen_outer_physical_scale,←dist_eq_norm] at hTailP
  change |h-c|≤2*H*a^((1:ℝ)/2)*b₃ at hTailP
  have hAhalf:a^((1:ℝ)/2)≤1:=by
    have I:=Real.rpow_le_rpow ha0.le (ha1 m) (by norm_num:0≤(1:ℝ)/2)
    simpa using I
  have hb1:0≤b₁:=Real.rpow_nonneg (mul_nonneg hz.le hℓ.le) _
  have hb2:0≤b₂:=by dsimp [b₂];positivity
  have hb3:0≤b₃:=Real.rpow_nonneg (mul_nonneg hz.le hℓ.le) _
  have hL:0≤L:=by dsimp [L,tfOuterWeylLip];exact mul_nonneg tf_weyl_coeff_pos.le (by positivity)
  have hTailP':|c-h|≤2*H*b₃:=by
    rw [abs_sub_comm]
    exact hTailP.trans (by nlinarith only [mul_le_mul_of_nonneg_right hAhalf (mul_nonneg (by positivity:0≤2*H) hb3)])
  have hTFP:∀ x∈ball (0:X) 4,|g x-c|≤L*(8*b₁+(2+2*B)*b₂):=by
    intro x hx
    simpa only [g,c,L,tfOuterWeylLip,b₁,b₂,a,ℓ,s,mul_assoc] using tf_outer_normalized_density R α tf ν hZ hε hB hLarge hSep
      (fun j=>(hq.le.trans (ha j))) ha1 hTot hScreen hν hEuler m p hhi hlo x hx

  intro x hx
  calc
    _=|(g x-c)+(c-h)|:=by congr 1;ring
    _≤|g x-c|+|c-h|:=abs_add_le _ _
    _≤_:=add_le_add (hTFP x hx) hTailP'
end
end ScottKinetic
#print axioms ScottKinetic.tf_outer_model_pointwise
