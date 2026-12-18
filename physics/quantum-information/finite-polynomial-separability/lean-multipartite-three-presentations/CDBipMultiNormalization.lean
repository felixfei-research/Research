import CDBipPPTTraceOne
import MultipartiteDensity24

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

def multiUnitProducts : Set (Matrix ((i : P)→Y i) ((i : P)→Y i) ℂ) :=
  { A | ∃ u : (i : P)→Y i→ℂ, (∀ i, normSum (u i)=1) ∧ A=multiProductRankOne24 u }

def multiSep := convexHull ℝ (multiUnitProducts Y)

theorem tensor_normSum (u : (i : P)→Y i→ℂ) :
    normSum (tensorCoordinates24 u) = ∏ i, normSum (u i) := by
  unfold normSum tensorCoordinates24
  simp_rw [map_prod]
  exact (Fintype.prod_sum (fun i (x : Y i)=>normSq (u i x))).symm

theorem multiUnitProducts_nonempty : (multiUnitProducts Y).Nonempty := by
  classical
  let u (i : P) : Y i→ℂ := Pi.single (Classical.choice (inferInstance : Nonempty (Y i))) 1
  refine ⟨multiProductRankOne24 u,u,?_ ,rfl⟩
  intro i
  simp [normSum,u,Pi.single_apply]

theorem multiSep_density {A : Matrix ((i : P)→Y i) ((i : P)→Y i) ℂ}
    (hA : A∈multiSep Y) : density A := by
  apply (convexHull_min _ convex_density) hA
  rintro - ⟨u,hu,rfl⟩
  refine ⟨outer_psd (tensorCoordinates24 u),?_⟩
  change Matrix.trace (outer (tensorCoordinates24 u) : Matrix ((i : P)→Y i) ((i : P)→Y i) ℂ)=1
  rw [outer_trace,tensor_normSum]
  simp [hu]

theorem productRankOne_normalized_nonzero (u : (i : P)→Y i→ℂ) :
    ∃ t ≥ (0:ℝ), ∃ v : (i : P)→Y i→ℂ, (∀ i,normSum (v i)=1) ∧
      multiProductRankOne24 u = t • multiProductRankOne24 v := by
  classical
  by_cases hzero : ∃ i, normSum (u i)=0
  · obtain ⟨i,hi⟩ := hzero
    have hu (x : Y i) : u i x=0 := by
      exact normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _=>normSq_nonneg (u i j))).mp hi x (Finset.mem_univ _))
    have hT (x : (i : P)→Y i) : tensorCoordinates24 u x=0 := by
      unfold tensorCoordinates24
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hu (x i))
    obtain ⟨M,v,hv,hM⟩ := multiUnitProducts_nonempty Y
    refine ⟨0,le_rfl,v,hv,?_⟩
    ext x y
    simp [multiProductRankOne24,hT]
  · push_neg at hzero
    let d := fun i=>Real.sqrt (normSum (u i))
    have hp (i : P) : 0<normSum (u i) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j _=>normSq_nonneg (u i j))) (Ne.symm (hzero i))
    have hd (i) : 0<d i := Real.sqrt_pos.mpr (hp i)
    let v (i : P) (x : Y i) := ((d i:ℂ))⁻¹ * u i x
    have hv (i : P) : normSum (v i)=1 := by
      have he : normSq ((d i:ℝ):ℂ)=normSum (u i) := by
        rw [normSq_ofReal,←pow_two]
        exact Real.sq_sqrt (hp i).le
      simp only [normSum,v,map_mul,map_inv₀,←Finset.mul_sum,he]
      change (normSum (u i))⁻¹ * normSum (u i)=1
      exact inv_mul_cancel₀ (hp i).ne'
    have hV (i : P) (x : Y i) : u i x=(d i:ℂ)*v i x := by
      simp only [v,←mul_assoc]
      rw [mul_inv_cancel₀ (by exact_mod_cast (hd i).ne'),one_mul]
    let a := ∏ i,d i
    have ha : 0≤a := Finset.prod_nonneg (fun i _=>(hd i).le)
    have hTensor (x : (i : P)→Y i) : tensorCoordinates24 u x=(a:ℂ)*tensorCoordinates24 v x := by
      unfold tensorCoordinates24 a
      simp_rw [hV,Finset.prod_mul_distrib,Complex.ofReal_prod]
    refine ⟨a^2,sq_nonneg _,v,hv,?_⟩
    ext x y
    change tensorCoordinates24 u x*star (tensorCoordinates24 u y) = _
    simp [hTensor,Matrix.smul_apply,Complex.real_smul,multiProductRankOne24,StarMul.star_mul,Complex.star_def]
    ring

def coneOfMultiSep : Set (Matrix ((i : P)→Y i) ((i : P)→Y i) ℂ) :=
  { A | ∃ t : ℝ, 0≤t ∧ ∃ B∈multiSep Y, A=t • B }

theorem multi_cone_exact {A : Matrix ((i : P)→Y i) ((i : P)→Y i) ℂ} :
    A ∈ multiSeparableCone24 Y ↔ A ∈ coneOfMultiSep Y := by
  classical
  constructor
  · intro h
    change A ∈ AddSubmonoid.closure (multiSeparableGenerators24 Y) at h
    induction h using AddSubmonoid.closure_induction with
    | mem M hM =>
      obtain ⟨u,a,ha,rfl⟩ := hM
      obtain ⟨t,ht,v,hv,he⟩ := productRankOne_normalized_nonzero Y u
      refine ⟨a*t,mul_nonneg ha ht,multiProductRankOne24 v,
        subset_convexHull ℝ _ ⟨v,hv,rfl⟩,?_⟩
      rw [he]
      ext i j
      simp only [Matrix.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
      ring
    | zero =>
      obtain ⟨B,hB⟩ := multiUnitProducts_nonempty Y
      exact ⟨0,le_rfl,B,subset_convexHull ℝ _ hB,by simp⟩
    | add A B _ _ hA hB =>
      obtain ⟨a,ha,M,hM,rfl⟩ := hA
      obtain ⟨b,hb,N,hN,rfl⟩ := hB
      by_cases h0 : a+b=0
      · have ha0 : a=0 := by linarith
        have hb0 : b=0 := by linarith
        exact ⟨0,le_rfl,M,hM,by simp [ha0,hb0]⟩
      · have hh : 0<a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
        refine ⟨a+b,hh.le,(a/(a+b)) • M+(b/(a+b)) • N,?_ ,?_⟩
        · exact (convex_convexHull ℝ _ hM hN (div_nonneg ha hh.le) (div_nonneg hb hh.le)
            (by rw [←add_div,div_self hh.ne']))
        · simp only [smul_add,smul_smul]
          congr 1 <;> field_simp
  · rintro ⟨t,ht,B,hB,rfl⟩
    apply multiSeparableCone24_smul t ht
    have hC : Convex ℝ (↑(multiSeparableCone24 Y) :
        Set (Matrix ((i : P)→Y i) ((i : P)→Y i) ℂ)) := by
      intro A hA B hB a b ha hb _
      exact (multiSeparableCone24 Y).add_mem
        (multiSeparableCone24_smul a ha hA) (multiSeparableCone24_smul b hb hB)
    apply (convexHull_min _ hC) hB
    rintro - ⟨v,hv,rfl⟩
    apply AddSubmonoid.subset_closure
    exact ⟨v,1,zero_le_one,by simp⟩

theorem normalized_multiSep_iff {A : Matrix ((i : P)→Y i) ((i : P)→Y i) ℂ}
    (ht : A.trace=1) : A∈multiSep Y ↔ A∈multiSeparableCone24 Y := by
  rw [multi_cone_exact Y]
  constructor
  · intro h
    exact ⟨1,zero_le_one,A,h,by simp⟩
  · rintro ⟨d,hd,B,hB,rfl⟩
    rw [Matrix.trace_smul,(multiSep_density Y hB).2,Complex.real_smul,mul_one] at ht
    have hd' : d=1 := by exact_mod_cast ht
    simpa [hd'] using hB

#print axioms multi_cone_exact
#print axioms normalized_multiSep_iff
end CDBipartite
