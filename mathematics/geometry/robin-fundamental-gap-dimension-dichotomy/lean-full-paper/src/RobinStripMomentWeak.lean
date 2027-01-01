import RobinProductL2Moment
import RobinStripWeakPairings
import RobinStripReferenceTest
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
set_option maxHeartbeats 1900000
def StripMomentTests (J:Set ℝ) (A χ:ℝ→ℝ) (P Q:ℝ×ℝ→ℝ):Prop:=
  ∀ g η:ℝ→ℝ,ContDiff ℝ ∞ g→HasCompactSupport g→tsupport g⊆J→
    ContDiff ℝ ∞ η→HasCompactSupport η→tsupport η⊆Ioo (0:ℝ) 1→
    (∫ p:ℝ×ℝ,g p.1*η p.2*P p)=-(∫ x,deriv g x*A x)*(∫ y,η y*χ y) ∧
    (∫ p:ℝ×ℝ,g p.1*η p.2*Q p)=-(∫ x,g x*A x)*(∫ y,deriv η y*χ y)
theorem strip_moment_tests_of_pairings (J:Set ℝ) (a b k:ℝ) (V:Lp ℝ 2 (volume:Measure (Point 2)))
    (P:Fin 2→Lp ℝ 2 (volume:Measure (Point 2)))
    (hA:∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),V (stripCoordinates a b p)=stripProfile J a b k V p.1*stripCosCut k p.2)
    (h:∀ g η:ℝ→ℝ,ContDiff ℝ ∞ g→HasCompactSupport g→tsupport g⊆J→ContDiff ℝ ∞ η→HasCompactSupport η→tsupport η⊆Ioo (0:ℝ) 1→
      (∫ p:ℝ×ℝ,g p.1*η p.2*(P 0 (stripCoordinates a b p)+a*P 1 (stripCoordinates a b p)))=
        -(∫ p:ℝ×ℝ,deriv g p.1*η p.2*V (stripCoordinates a b p)) ∧
      (∫ p:ℝ×ℝ,g p.1*η p.2*P 1 (stripCoordinates a b p))=
        -(∫ p:ℝ×ℝ,g p.1*deriv η p.2*V (stripCoordinates a b p))) :
    StripMomentTests J (stripProfile J a b k V) (stripCosCut k)
      (fun p=>P 0 (stripCoordinates a b p)+a*P 1 (stripCoordinates a b p))
      (fun p=>P 1 (stripCoordinates a b p)) := by
  intro g η hg hgc hgS hη hηc hηS
  have H:=h g η hg hgc hgS hη hηc hηS
  let A:=stripProfile J a b k V
  let χ:=stripCosCut k
  have hE (f ψ:ℝ→ℝ):(∫ p:ℝ×ℝ,f p.1*ψ p.2*V (stripCoordinates a b p))=(∫ x,f x*A x)*(∫ y,ψ y*χ y):=by
    have H:(∫ p:ℝ×ℝ,f p.1*ψ p.2*V (stripCoordinates a b p))=∫ p:ℝ×ℝ,(f p.1*A p.1)*(ψ p.2*χ p.2):=by
      apply integral_congr_ae
      filter_upwards [hA] with p hp
      rw [hp]
      change f p.1*ψ p.2*(A p.1*χ p.2)=_
      ring
    rw [H]
    change (∫ p:ℝ×ℝ,(fun x=>f x*A x) p.1*(fun y=>ψ y*χ y) p.2 ∂((volume:Measure ℝ).prod volume))=_
    exact integral_prod_mul (fun x=>f x*A x) (fun y=>ψ y*χ y)
  rw [hE,hE] at H
  exact ⟨by linarith only [H.1],by linarith only [H.2]⟩
theorem strip_moment_weak_derivative (J:Set ℝ) (A χ:ℝ→ℝ) (P Q:ℝ×ℝ→ℝ)
    (hP:Measurable P) (hp:MemLp P 2 volume) (h:StripMomentTests J A χ P Q)
    {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η) (hηc:HasCompactSupport η) (hηS:tsupport η⊆Ioo (0:ℝ) 1)
    (hηm:(∫ y,η y*χ y)=1) :
    IntervalWeakDerivative J A (productMoment P η) := by
  intro g hg hgc hgS
  have H:=(h g η hg hgc hgS hη hηc hηS).1
  rw [product_moment_pairing hP hp hη.continuous.measurable (hη.continuous.memLp_of_hasCompactSupport hηc)
    hg.continuous.measurable (hg.continuous.memLp_of_hasCompactSupport hgc),hηm,mul_one] at H
  linarith
theorem strip_moment_weak_id (J:Set ℝ) (hJ:IsOpen J) (A B χ:ℝ→ℝ) (P Q:ℝ×ℝ→ℝ)
    (hP:Measurable P) (hp:MemLp P 2 volume) (hQ:Measurable Q) (hq:MemLp Q 2 volume)
    (hA:MemLp A 2 volume) (hB:MemLp B 2 volume)
    (hW:IntervalWeakDerivative J A B) (h:StripMomentTests J A χ P Q)
    {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η) (hηc:HasCompactSupport η) (hηS:tsupport η⊆Ioo (0:ℝ) 1) :
    ∀ᵐ x ∂(volume:Measure ℝ),x∈J→
      productMoment P η x=(∫ y,η y*χ y)*B x ∧
      productMoment Q η x=-(∫ y,deriv η y*χ y)*A x := by
  let c:=∫ y,η y*χ y
  let d:= -(∫ y,deriv η y*χ y)
  have hηL:MemLp η 2 volume:=hη.continuous.memLp_of_hasCompactSupport hηc
  have hPL:=product_moment_memLp hP hp.integrable_sq hη.continuous.measurable hηL
  have hQL:=product_moment_memLp hQ hq.integrable_sq hη.continuous.measurable hηL
  have HP:=hJ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((hPL.sub (hB.const_mul c)).locallyIntegrable (by norm_num)).locallyIntegrableOn J) (fun g hg hgc hgS=>by
      have hGL:MemLp g 2 volume:=hg.continuous.memLp_of_hasCompactSupport hgc
      have H:=(h g η hg hgc hgS hη hηc hηS).1
      rw [product_moment_pairing hP hp hη.continuous.measurable hηL hg.continuous.measurable hGL,hW g hg hgc hgS] at H
      change (∫ x,g x*(productMoment P η x-c*B x))=0
      have h1:Integrable (fun x=>g x*productMoment P η x) volume:=hGL.integrable_mul hPL
      have h2:Integrable (fun x=>g x*(c*B x)) volume:=hGL.integrable_mul (hB.const_mul c)
      simp_rw [mul_sub]
      rw [integral_sub h1 h2]
      have hE:(∫ x,g x*(c*B x))=c*(∫ x,g x*B x):=by
        rw [←integral_const_mul];apply integral_congr_ae;exact ae_of_all _ fun x=>by ring
      rw [hE]
      dsimp [c];linarith only [H])
  have HQ:=hJ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((hQL.sub (hA.const_mul d)).locallyIntegrable (by norm_num)).locallyIntegrableOn J) (fun g hg hgc hgS=>by
      have hGL:MemLp g 2 volume:=hg.continuous.memLp_of_hasCompactSupport hgc
      have H:=(h g η hg hgc hgS hη hηc hηS).2
      rw [product_moment_pairing hQ hq hη.continuous.measurable hηL hg.continuous.measurable hGL] at H
      change (∫ x,g x*(productMoment Q η x-d*A x))=0
      have h1:Integrable (fun x=>g x*productMoment Q η x) volume:=hGL.integrable_mul hQL
      have h2:Integrable (fun x=>g x*(d*A x)) volume:=hGL.integrable_mul (hA.const_mul d)
      simp_rw [mul_sub]
      rw [integral_sub h1 h2]
      have hE:(∫ x,g x*(d*A x))=d*(∫ x,g x*A x):=by
        rw [←integral_const_mul];apply integral_congr_ae;exact ae_of_all _ fun x=>by ring
      rw [hE]
      dsimp [d];linarith only [H])
  filter_upwards [HP,HQ] with x hx hy hX
  exact ⟨sub_eq_zero.mp (hx hX),sub_eq_zero.mp (hy hX)⟩
#print axioms strip_moment_tests_of_pairings
#print axioms strip_moment_weak_derivative
#print axioms strip_moment_weak_id
end RobinFull
