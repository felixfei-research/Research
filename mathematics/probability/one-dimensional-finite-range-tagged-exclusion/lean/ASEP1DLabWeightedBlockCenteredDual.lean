import ASEP1DGenericOverlapCauchy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labWeightedBlockCentered (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (a b i j:ℤ→ℤ) (w:ℤ→ℝ):LineCylinderSpace:=
  ∑x∈V,w x • labBlockCenteredCylinder ρ hρ hρ1 (Finset.Icc (a x) (b x)) (i x) (j x)

theorem labWeightedBlockCentered_dualSq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (V U:Finset ℤ) (a b i j:ℤ→ℤ) (w:ℤ→ℝ)
    (hi:∀x∈V,i x∈Finset.Icc (a x) (b x)) (hj:∀x∈V,j x∈Finset.Icc (a x) (b x))
    (hij:∀x∈V,i x≠j x) (hV:∀x∈V,2≤(Finset.Icc (a x) (b x)).card)
    (hW:∀x∈V,Finset.Ico (a x) (b x)⊆U) (L M:ℕ)
    (hL:∀x∈V,(Finset.Ico (a x) (b x)).card≤L)
    (hM:∀z∈U,(V.filter (fun x=>z∈Finset.Ico (a x) (b x))).card≤M):
    (inner ℝ (lineCylinderToLp ρ hρ hρ1 (labWeightedBlockCentered ρ hρ hρ1 V a b i j w))
      (lineCylinderToLp ρ hρ hρ1 F))^2≤
        16*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)*(∑z∈U,labAdjacentDistance ρ hρ hρ1 F z ^ 2):=by
  let A:=lineCylinderToLp ρ hρ hρ1
  let χ:=ρ*(1-ρ)
  have hχ:0≤χ:=mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)
  let W:=fun x=>Finset.Ico (a x) (b x)
  let d:=labAdjacentDistance ρ hρ hρ1 F
  let e:=fun x=>inner ℝ (A (labBlockCenteredCylinder ρ hρ hρ1 (Finset.Icc (a x) (b x)) (i x) (j x))) (A F)
  have he(x:ℤ)(hx:x∈V):|e x|≤4*χ*∑z∈W x,d z:=
    labBlockCentered_localDual ρ hρ hρ1 F (a x) (b x) (i x) (j x) (hi x hx) (hj x hx) (hij x hx) (hV x hx)
  unfold labWeightedBlockCentered
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]
  change (∑x∈V,w x*e x)^2≤16*χ^2*(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)*(∑z∈U,d z^2)
  have hA:|∑x∈V,w x*e x|≤4*χ*∑x∈V,|w x| * (∑z∈W x,d z):=by
    calc
      _≤∑x∈V,|w x*e x|:=Finset.abs_sum_le_sum_abs _ _
      _=∑x∈V,|w x| * |e x|:=by simp only [abs_mul]
      _≤∑x∈V,|w x| * (4*χ*∑z∈W x,d z):=Finset.sum_le_sum fun x hx=>mul_le_mul_of_nonneg_left (he x hx) (abs_nonneg _)
      _=_:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x hx;ring
  have hB:0≤4*χ*∑x∈V,|w x| * (∑z∈W x,d z):=(abs_nonneg _).trans hA
  have hC:=finsetOverlap_cauchy V U W hW L M hL hM w d
  calc
    _=|∑x∈V,w x*e x|^2:=(sq_abs _).symm
    _≤(4*χ*∑x∈V,|w x| * (∑z∈W x,d z))^2:=pow_le_pow_left₀ (abs_nonneg _) hA _
    _=(4*χ)^2*(∑x∈V,|w x| * (∑z∈W x,d z))^2:=by rw [mul_pow]
    _≤(4*χ)^2*((L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)*(∑z∈U,d z^2)):=mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    _=_:=by ring
#print axioms labWeightedBlockCentered_dualSq
end
end ASEP1D
