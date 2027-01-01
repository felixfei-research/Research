import RobinStripRankGlobal
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1600000
theorem strip_profile_square_integrable (J:Set ℝ) (hJ:MeasurableSet J) (a b k:ℝ) (V:Lp ℝ 2 (volume:Measure (Point 2)))
    (hk:0≤k) (hk':k≤Real.pi)
    (hA:∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),V (stripCoordinates a b p)=stripProfile J a b k V p.1*stripCosCut k p.2):
    Integrable (fun x=>(stripProfile J a b k V x)^2) volume := by
  let C:=stripCoordinates a b
  let A:=stripProfile J a b k V
  let χ:=stripCosCut k
  let m:=stripCosMass k
  have hm:0<m:=strip_cos_mass_pos hk hk'
  have hI:Integrable (fun p:ℝ×ℝ=>(V (C p))^2) volume:=
    (strip_coordinates_preserving a b).integrable_comp_emb C.measurableEmbedding |>.2 ((Lp.memLp V).integrable_sq)
  have hI':Integrable (fun p:ℝ×ℝ=>(A p.1*χ p.2)^2) volume:=hI.congr (hA.mono fun p hp=>by change V (C p)^2=_;rw [hp])
  have hF:=hI'.integral_prod_left
  have hχ:(∫ y,χ y^2)=m:=by
    rw [show (fun y=>χ y^2)=(Ioo (0:ℝ) 1).indicator (fun y=>stripCos k y^2) from by
      funext y;by_cases hy:y∈Ioo (0:ℝ) 1 <;> simp [χ,stripCosCut,hy],integral_indicator measurableSet_Ioo]
    rfl
  have hEq (x:ℝ):(∫ y,(A x*χ y)^2)=m*A x^2:=by
    rw [show (fun y=>(A x*χ y)^2)=(fun y=>A x^2*χ y^2) from by funext y;ring,integral_const_mul,hχ,mul_comm]
  have hM:Integrable (fun x=>m*A x^2) volume:=hF.congr (ae_of_all _ hEq)
  apply (hM.const_mul m⁻¹).congr
  exact ae_of_all _ fun x=>by change m⁻¹*(m*A x^2)=A x^2;rw [←mul_assoc,inv_mul_cancel₀ hm.ne',one_mul]
theorem strip_profile_cross (J:Set ℝ) (a b k:ℝ) (V W:Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),V (stripCoordinates a b p)=stripProfile J a b k V p.1*stripCosCut k p.2)
    (hW:∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),W (stripCoordinates a b p)=stripProfile J a b k W p.1*stripCosCut k p.2) :
    (∫ z,V z*W z)=stripCosMass k*(∫ x,stripProfile J a b k V x*stripProfile J a b k W x) := by
  let C:=stripCoordinates a b
  let A:=stripProfile J a b k V
  let B:=stripProfile J a b k W
  let χ:=stripCosCut k
  let m:=stripCosMass k
  have hI:Integrable (fun p:ℝ×ℝ=>V (C p)*W (C p)) volume:=
    (strip_coordinates_preserving a b).integrable_comp_emb C.measurableEmbedding |>.2 ((Lp.memLp V).integrable_mul (Lp.memLp W))
  rw [←(strip_coordinates_preserving a b).integral_comp C.measurableEmbedding (fun z=>V z*W z)]
  have hEq:(∫ p:ℝ×ℝ,V (C p)*W (C p))=∫ p:ℝ×ℝ,(A p.1*B p.1)*χ p.2^2:=by
    apply integral_congr_ae
    filter_upwards [hV,hW] with p hp hq
    change V (C p)*W (C p)=_
    rw [hp,hq]
    change A p.1*χ p.2*(B p.1*χ p.2)=_
    ring
  rw [hEq]
  change (∫ p:ℝ×ℝ,(fun x=>A x*B x) p.1*(fun y=>χ y^2) p.2 ∂((volume:Measure ℝ).prod volume))=_
  rw [integral_prod_mul (fun x=>A x*B x) (fun y=>χ y^2)]
  have hχ:(∫ y,χ y^2)=m:=by
    rw [show (fun y=>χ y^2)=(Ioo (0:ℝ) 1).indicator (fun y=>stripCos k y^2) from by
      funext y;by_cases hy:y∈Ioo (0:ℝ) 1 <;> simp [χ,stripCosCut,hy],integral_indicator measurableSet_Ioo]
    rfl
  rw [hχ]
  exact mul_comm _ _
#print axioms strip_profile_square_integrable
#print axioms strip_profile_cross
end RobinFull
