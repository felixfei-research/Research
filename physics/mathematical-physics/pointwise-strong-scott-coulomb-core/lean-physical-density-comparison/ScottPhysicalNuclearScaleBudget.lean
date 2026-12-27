import ScottContinuousDensityScaling

namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric
open scoped Topology BigOperators
local notation "X" => Space 3
variable {M:ℕ}

theorem physical_inner_nuclear_budget (Z:Fin M→ℝ){Q:ℝ}(hQ:0<Q)(hSum:(∑ j,Z j)≤Q):
    (∑ j,(1/Q)*Z j)≤1:=by
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hSum (one_div_pos.mpr hQ).le).trans (by field_simp [hQ.ne'] <;> norm_num)

/-- Uniform actual nuclear potential on the outer B4 cell. The
small local scale compared with the distance to every nucleus gives
a non-singular pointwise bound independent of the molecular size. -/
theorem physical_outer_nuclear_budget (R:Fin M→X)(Z:Fin M→ℝ)(hZ:∀ j,0≤Z j)
    {Q ℓ:ℝ}(hQ:0<Q)(hℓ:0<ℓ)(hSum:(∑ j,Z j)≤Q)
    (p:X)(hNear:∀ j,ℓ≤dist p (R j))(hScale:8*outerScale Q ℓ≤ℓ):
    ∀ x∈ball (0:X) 4,
      |tagNuclearPotential (fun j=>outerScale Q ℓ*Z j)
        (scaledNuclei R (outerScale Q ℓ) (physicalScaleCenter (outerScale Q ℓ) p)) x|≤2:=by
  let a:=outerScale Q ℓ
  have ha:0<a:=Real.sqrt_pos.2 (div_pos hℓ hQ)
  have haSq:a^2=ℓ/Q:=Real.sq_sqrt (div_nonneg hℓ.le hQ.le)
  intro x hx
  have hxN:‖x‖<4:=by simpa [mem_ball,dist_zero_right] using hx
  let c:=scaledNuclei R a (physicalScaleCenter a p)
  have hc(j:Fin M):ℓ/(2*a)≤‖x-c j‖:=by
    have hR:‖R j-p‖≥ℓ:=by simpa [dist_comm p (R j),dist_eq_norm] using hNear j
    have hC:‖c j‖=a⁻¹*‖R j-p‖:=by
      rw [show c j=scaledNuclei R a (physicalScaleCenter a p) j by rfl,physical_scaled_nuclei,
        norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    have hClo:ℓ/a≤‖c j‖:=by
      rw [hC,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr ha.le)
    have hm:‖c j‖≤‖x-c j‖+‖x‖:=by
      have h:=norm_sub_le x (x-c j)
      rw [show x-(x-c j)=c j by abel] at h
      linarith
    have h8:(8:ℝ)≤ℓ/a:=(le_div_iff₀ ha).2 hScale
    have hhalf:ℓ/(2*a)=ℓ/a/2:=by field_simp [ha.ne']
    rw [hhalf]
    linarith
  have ht(j:Fin M):tagHardyWeight 0 (c j) x≤(2*a)/ℓ:=by
    have hR:0<‖x-c j‖:=(div_pos hℓ (mul_pos (by norm_num) ha)).trans_le (hc j)
    unfold tagHardyWeight coulombR
    rw [zero_pow (by norm_num),zero_add,Real.sqrt_sq (norm_nonneg _)]
    have H:=inv_anti₀ (div_pos hℓ (mul_pos (by norm_num) ha)) (hc j)
    simpa [one_div,inv_div] using H
  have hNon:0≤tagNuclearPotential (fun j=>a*Z j) c x:=by
    unfold tagNuclearPotential tagHardyWeight
    exact Finset.sum_nonneg (fun j _=>mul_nonneg (mul_nonneg ha.le (hZ j)) (one_div_nonneg.mpr (Real.sqrt_nonneg _)))
  change |tagNuclearPotential (fun j=>a*Z j) c x|≤2
  rw [abs_of_nonneg hNon]
  unfold tagNuclearPotential
  calc
    _≤∑ j, a*Z j*(2*a/ℓ):=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (ht j) (mul_nonneg ha.le (hZ j)))
    _=(2*a^2/ℓ)*(∑ j,Z j):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    _≤(2*a^2/ℓ)*Q:=mul_le_mul_of_nonneg_left hSum (by positivity)
    _=2:=by rw [haSq];field_simp [hQ.ne',hℓ.ne']

/-- Separated nuclei and sufficiently large total charge give the
two exact outer-scale geometric inequalities, uniformly throughout
each growing core. -/
theorem physical_outer_geometry_from_separation (R:Fin M→X){Z ε:ℝ}
    (hZ:0<Z)(hLarge:64≤Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→2*coreRadius Z ε≤dist (R i) (R j)):
    ∀ m p,dist p (R m)≤coreRadius Z ε→innerRadius Z≤dist p (R m)→
      (∀ j,dist p (R m)≤dist p (R j)) ∧ 8*outerScale Z (dist p (R m))≤dist p (R m):=by
  intro m p hp hlo
  let ℓ:=dist p (R m)
  have hℓ:0<ℓ:=(Real.rpow_pos_of_pos hZ _).trans_le hlo
  have hzmul:Z*innerRadius Z=Z^((1:ℝ)/20):=by
    unfold innerRadius
    calc
      Z*Z^(-1+(1:ℝ)/20)=Z^(1:ℝ)*Z^(-1+(1:ℝ)/20):=by rw [Real.rpow_one]
      _=Z^((1:ℝ)+(-1+1/20)):=(Real.rpow_add hZ _ _).symm
      _=_:=by congr 1;ring
  have hzℓ:64≤Z*ℓ:=hLarge.trans (by rw [←hzmul]; exact mul_le_mul_of_nonneg_left hlo hZ.le)
  refine ⟨?_,?_⟩
  · intro j
    by_cases h:m=j
    · subst j;rfl
    · have H:=hSep m j h
      have ht:=dist_triangle (R m) p (R j)
      rw [dist_comm (R m) p] at ht
      linarith
  · change 8*Real.sqrt (ℓ/Z)≤ℓ
    have hq:0<ℓ/Z:=div_pos hℓ hZ
    have hs:=Real.sq_sqrt hq.le
    have hmul:64*ℓ≤ℓ^2*Z:=by nlinarith [mul_le_mul_of_nonneg_right hzℓ hℓ.le]
    have hdiv:64*(ℓ/Z)≤ℓ^2:=by
      rw [←mul_div_assoc]
      exact (div_le_iff₀ hZ).2 hmul
    nlinarith [Real.sqrt_nonneg (ℓ/Z)]

end
end ScottKinetic
#print axioms ScottKinetic.physical_inner_nuclear_budget
#print axioms ScottKinetic.physical_outer_nuclear_budget

#print axioms ScottKinetic.physical_outer_geometry_from_separation
