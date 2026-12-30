import ASEP1DGapPrefixProduct
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def reflectRaw : ℤ ↪ ℤ:=⟨fun x=> -1-x,by intro x y h;change -1-x= -1-y at h;omega⟩
def gapLeftOccupied (g:ℕ→ℕ) (m:ℕ):Finset ℤ:=(gapOccupied g m).map reflectRaw
def gapLeftVacant (g:ℕ→ℕ) (m:ℕ):Finset ℤ:=(gapVacant g m).map reflectRaw
theorem rightBlock_nonneg {k:ℤ} (hk:0≤k) {m:ℕ} {x:ℤ} (hx:x∈rightBlock k m):0≤x:=by
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  change 0≤k+(j:ℤ);omega
theorem gapOccupied_nonneg {g:ℕ→ℕ} {m:ℕ} {x:ℤ} (hx:x∈gapOccupied g m):0≤x:=
  rightBlock_nonneg (by norm_num) (gapOccupied_subset g m hx)
theorem gapVacant_nonneg {g:ℕ→ℕ} {m:ℕ} {x:ℤ} (hx:x∈gapVacant g m):0≤x:=
  rightBlock_nonneg (by norm_num) (Finset.mem_sdiff.mp hx).1
theorem reflect_negative {S:Finset ℤ} (hS:∀x∈S,0≤x) {x:ℤ} (hx:x∈S.map reflectRaw):x<0:=by
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  have h:=hS j hj
  change -1-j<0
  omega
theorem reflect_disjoint {A B:Finset ℤ} (hA:∀x∈A,0≤x) (hB:∀x∈B,0≤x):Disjoint A (B.map reflectRaw):=by
  rw [Finset.disjoint_left]
  intro x hx hb
  have h:=hA x hx;have h':=reflect_negative hB hb;omega
def twoSidedGapEvent (g h:ℕ→ℕ) (m n:ℕ):Set (ℤ→Bool):=
  patternEvent (gapOccupied g m∪gapLeftOccupied h n) (gapVacant g m∪gapLeftVacant h n)
theorem twoSidedGapProduct (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (g h:ℕ→ℕ) (m n:ℕ):
    palmMeasure ρ hρ hρ1 (twoSidedGapEvent g h m n)=
      ENNReal.ofReal ((∏j∈Finset.range m,ρ*(1-ρ)^(g j))*(∏j∈Finset.range n,ρ*(1-ρ)^(h j))):=by
  have hOO:Disjoint (gapOccupied g m) (gapLeftOccupied h n):=reflect_disjoint (fun _=>gapOccupied_nonneg) (fun _=>gapOccupied_nonneg)
  have hVV:Disjoint (gapVacant g m) (gapLeftVacant h n):=reflect_disjoint (fun _=>gapVacant_nonneg) (fun _=>gapVacant_nonneg)
  have hOV:Disjoint (gapOccupied g m∪gapLeftOccupied h n) (gapVacant g m∪gapLeftVacant h n):=by
    rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
    refine ⟨⟨gapVacant_disjoint g m,reflect_disjoint (fun _=>gapOccupied_nonneg) (fun _=>gapVacant_nonneg)⟩,⟨(reflect_disjoint (fun _=>gapVacant_nonneg) (fun _=>gapOccupied_nonneg)).symm,?_⟩⟩
    unfold gapLeftOccupied gapLeftVacant
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
    obtain ⟨b,hb,he⟩:=Finset.mem_map.mp hy
    have hab:b=a:=reflectRaw.injective he
    subst b
    exact Finset.disjoint_left.mp (gapVacant_disjoint h n) ha hb
  unfold twoSidedGapEvent
  rw [patternMass ρ hρ hρ1 _ _ hOV,Finset.card_union_of_disjoint hOO,Finset.card_union_of_disjoint hVV]
  simp only [gapLeftOccupied,gapLeftVacant,Finset.card_map,gapOccupied_card,gapVacant_card]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_range,Finset.prod_pow_eq_pow_sum,pow_add]
  ring
#print axioms rightBlock_nonneg
#print axioms gapOccupied_nonneg
#print axioms gapVacant_nonneg
#print axioms reflect_negative
#print axioms reflect_disjoint
#print axioms twoSidedGapProduct
end
end ASEP1D
