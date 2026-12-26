import ScottCutoffCompactGraph

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Actual local tag mass bounded by the model mass and the raw signed-test
L¹ density difference on the *same B4 cell*. -/
theorem tag_local_mass_from_raw_comparison (U:Space→V)(d e:Space→ℝ)
    (hU:MemLp U 2 volume)
    (hRep:d=ᵐ[volume.restrict (ball (0:Space) 4)] (fun x=>‖U x‖^2))
    (he:IntegrableOn e (ball (0:Space) 4))
    (hErr:IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 4)):
    tagLocalMass U≤(∫ x in ball (0:Space) 4,e x)+(∫ x in ball (0:Space) 4,|d x-e x|) :=by
  have hSq:Integrable (fun x:Space=>‖U x‖^2):=(memLp_two_iff_integrable_sq_norm hU.1).mp hU
  have hI:IntegrableOn d (ball (0:Space) 4):=hSq.integrableOn.congr hRep.symm
  unfold tagLocalMass
  rw [←integral_congr_ae hRep,←integral_add he hErr]
  apply integral_mono_ae hI (he.add hErr)
  exact ae_of_all _ (fun x=>by change d x≤e x+|d x-e x|; linarith [le_abs_self (d x-e x)])

theorem actual_inner_raw_mass_bound (U:Space→V)(d e:Space→ℝ)
    {Z L κ δ B A:ℝ}(hZ:1≤Z)(hL:0<L)(hLen:L≤2*Z^((1:ℝ)/20))
    (hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)(hA:0≤A)
    (hU:MemLp U 2 volume)
    (hRep:d=ᵐ[volume.restrict (ball (0:Space) 4)] (fun x=>‖U x‖^2))
    (he:IntegrableOn e (ball (0:Space) 4))
    (hErr:IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 4))
    (hModel:(∫ x in ball (0:Space) 4,e x)≤B*L^(-(3:ℝ)/2))
    (hRaw:(∫ x in ball (0:Space) 4,|d x-e x|)≤A*innerRawError Z L κ δ):
    tagLocalMass U≤(B+A*innerCoeff)*L^(-(3:ℝ)/2) :=by
  have hNorm:=actual_inner_raw_normalization hZ hL hδ (κ:=κ)
  have hBnd:=actual_inner_normalized_error_bound hZ hL hLen hκ
  have hZpow:Z^(-(1:ℝ)/12)≤1:=by
    rw [←Real.rpow_zero Z]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)
  have hC:=hNorm.trans (hBnd.trans (by simpa using mul_le_mul_of_nonneg_left hZpow innerCoeff_pos.le))
  let M:=L^(-(3:ℝ)/2)
  have hM:0≤M:=Real.rpow_nonneg hL.le _
  have hCancel:L^((3:ℝ)/2)*M=1:=by
    dsimp [M]
    rw [←Real.rpow_add hL]
    rw [show (3:ℝ)/2+(-(3:ℝ)/2)=0 by ring,Real.rpow_zero]
  have hRawBound:innerRawError Z L κ δ ≤ innerCoeff*M:=by
    calc
      _=(innerRawError Z L κ δ*L^((3:ℝ)/2))*M:=by rw [mul_assoc,hCancel,mul_one]
      _≤_:=mul_le_mul_of_nonneg_right hC hM
  have hMass:=tag_local_mass_from_raw_comparison U d e hU hRep he hErr
  have hE:=hRaw.trans (mul_le_mul_of_nonneg_left hRawBound hA)
  change tagLocalMass U≤(B+A*innerCoeff)*M
  change (∫ x in ball (0:Space) 4,e x)≤B*M at hModel
  nlinarith [hMass,hModel,hE]

theorem actual_outer_raw_mass_bound (U:Space→V)(d e:Space→ℝ)
    {Z ℓ δ ε B A:ℝ}(hZ:1≤Z)(hδ:0≤δ)(hε:0<ε)
    (hℓlo:innerRadius Z≤ℓ)(hℓhi:ℓ≤coreRadius Z ε)(hA:0≤A)
    (hU:MemLp U 2 volume)
    (hRep:d=ᵐ[volume.restrict (ball (0:Space) 4)] (fun x=>‖U x‖^2))
    (he:IntegrableOn e (ball (0:Space) 4))
    (hErr:IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 4))
    (hModel:(∫ x in ball (0:Space) 4,e x)≤B)
    (hRaw:(∫ x in ball (0:Space) 4,|d x-e x|)≤A*outerError Z ℓ δ):
    tagLocalMass U≤B+5*A :=by
  have hBnd:=actual_outer_normalized_error_bound hZ hδ hε hℓlo hℓhi
  have hZpow (e:ℝ)(he:e≤0):Z^e≤1:=by
    rw [←Real.rpow_zero Z]
    exact Real.rpow_le_rpow_of_exponent_le hZ he
  have hFive:outerError Z ℓ δ≤5:=hBnd.trans (by linarith [hZpow (-ε/3) (by linarith),hZpow (-(1:ℝ)/40) (by norm_num)])
  have hE:=hRaw.trans (mul_le_mul_of_nonneg_left hFive hA)
  have hMass:=tag_local_mass_from_raw_comparison U d e hU hRep he hErr
  linarith

theorem raw_error_b1_from_b4 (d e:Space→ℝ)
    (hErr:IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 4)):
    IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 1) ∧
      (∫ x in ball (0:Space) 1,|d x-e x|)≤(∫ x in ball (0:Space) 4,|d x-e x|) :=by
  have hSub:ball (0:Space) 1⊆ball (0:Space) 4:=ball_subset_ball (by norm_num)
  refine ⟨hErr.mono_set hSub,?_⟩
  exact setIntegral_mono_set hErr (ae_of_all _ (fun x=>abs_nonneg (d x-e x))) hSub.eventuallyLE

end
end ScottFourier
#print axioms ScottFourier.actual_inner_raw_mass_bound
#print axioms ScottFourier.actual_outer_raw_mass_bound
#print axioms ScottFourier.raw_error_b1_from_b4
