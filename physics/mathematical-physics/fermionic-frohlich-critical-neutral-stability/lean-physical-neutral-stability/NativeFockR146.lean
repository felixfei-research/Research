import NativeFockR145
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

theorem nonnegative_quadratic_Cauchy (a b c:ℝ)(ha:0≤a)(hb:0≤b)
    (hp:∀ t:ℝ,0≤a+2*t*c+t^2*b): |c|≤√a*√b := by
  have hsq:c^2≤a*b:=by
    by_cases h:b=0
    · subst b
      have hc:c=0:=by
        by_contra hc
        have H:=hp (-(a+1)/(2*c))
        have he:2*(-(a+1)/(2*c))*c=-(a+1):=by field_simp
        rw [he,mul_zero,add_zero] at H
        linarith
      simp [hc]
    · have hB:0<b:=lt_of_le_of_ne hb (Ne.symm h)
      have H:=hp (-c/b)
      have he:(a+2*(-c/b)*c+(-c/b)^2*b)*b=a*b-c^2:=by field_simp;ring
      rw [←sub_nonneg,←he]
      exact mul_nonneg H hb
  have hs:(√a*√b)^2=a*b:=by rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  have hs0:0≤√a*√b:=mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_contra h
  have hp':0<(|c|-√a*√b)*(|c|+√a*√b):=mul_pos (sub_pos.mpr (lt_of_not_ge h)) (by linarith [abs_nonneg c])
  rw [show (|c|-√a*√b)*(|c|+√a*√b)=|c|^2-(√a*√b)^2 by ring,sq_abs,hs] at hp'
  linarith

def testCombine {q:ℕ}(F G:∀ n,PhysicalSectorTest ι q n)(t:ℝ)(n:ℕ):PhysicalSectorTest ι q n:=
  combinePhysicalSectorTest (F n) (G n) t

def zeroFockTest (ι:Type*)[Fintype ι][DecidableEq ι](q:ℕ)(n:ℕ):PhysicalSectorTest ι q n:=
  zeroPhysicalSectorTest ι q n

def shiftedTestForm {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ):ℝ:=
  shiftedCorePhysicalForm K (sectorTestValues F) α

theorem shifted_test_form_eq_of_values {q:ℕ}(K:ℕ)(F G:∀ n,PhysicalSectorTest ι q n)(α:ℝ)
    (h:∀ n p,(F n).value p=(G n).value p):
    shiftedTestForm K F α=shiftedTestForm K G α := by
  unfold shiftedTestForm
  congr 1
  funext n p
  exact h n p

theorem shifted_test_form_bounds {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    (1/2:ℝ)*freePhysicalFormNormSq K (sectorTestValues F)≤shiftedTestForm K F α ∧
    shiftedTestForm K F α≤ (2*actualInteractionMassBound α (1/2) (Fintype.card ι)+2)*freePhysicalFormNormSq K (sectorTestValues F) :=
  physical_shifted_form_norm_equivalence K (sectorTestValues F) (fun n _=>(F n).smooth)
    (fun n _=>(F n).compact) (fun n _=>(F n).bosonic) α hα

theorem shifted_test_form_nonneg {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    0≤shiftedTestForm K F α := by
  apply le_trans _ (shifted_test_form_bounds K F α hα).1
  rw [sector_test_free_norm_sum]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun n _=>physical_sector_graph_normSq_nonneg _))

theorem shifted_test_form_zero {q:ℕ}(K:ℕ)(α:ℝ)(hα:0≤α):
    shiftedTestForm K (zeroFockTest ι q) α=0 := by
  have h:=shifted_test_form_bounds K (zeroFockTest ι q) α hα
  rw [sector_test_free_norm_sum] at h
  simp only [zeroFockTest,zero_physical_sector_test_graph,physical_sector_graph_zero_normSq,Finset.sum_const_zero,mul_zero] at h
  exact le_antisymm h.2 h.1

theorem shifted_test_form_interpolate {q:ℕ}(K:ℕ)(F G:∀ n,PhysicalSectorTest ι q n)(α t:ℝ):
    shiftedTestForm K (testCombine F G t) α=quadInterpolate (shiftedTestForm K F α) (shiftedTestForm K G α)
      (shiftedTestForm K (testCombine F G 1) α) (shiftedTestForm K (testCombine F G (-1)) α) t :=
  shifted_core_interpolate K (sectorTestValues F) (sectorTestValues G)
    (fun n _=>(F n).smooth) (fun n _=>(G n).smooth) (fun n _=>(F n).compact) (fun n _=>(G n).compact) α t

theorem shifted_test_form_polar_Cauchy {q:ℕ}(K:ℕ)(F G:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    |(shiftedTestForm K (testCombine F G 1) α-shiftedTestForm K (testCombine F G (-1)) α)/4|≤
      √(shiftedTestForm K F α)*√(shiftedTestForm K G α) := by
  apply nonnegative_quadratic_Cauchy _ _ _ (shifted_test_form_nonneg K F α hα) (shifted_test_form_nonneg K G α hα)
  intro t
  have h:=shifted_test_form_nonneg K (testCombine F G t) α hα
  rw [shifted_test_form_interpolate] at h
  unfold quadInterpolate at h
  linarith only [h]

theorem shifted_test_form_double {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    shiftedTestForm K (testCombine F F 1) α=4*shiftedTestForm K F α := by
  have hz:shiftedTestForm K (testCombine F F (-1)) α=0 := by
    rw [shifted_test_form_eq_of_values K _ (zeroFockTest ι q) α (by intro n p; simp [testCombine,combinePhysicalSectorTest,zeroFockTest,zeroPhysicalSectorTest]),
      shifted_test_form_zero K α hα]
  have h:=shifted_test_form_interpolate K F F α (-1)
  unfold quadInterpolate at h
  rw [hz] at h
  linarith only [h]

theorem shifted_test_form_neg {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    shiftedTestForm K (testCombine (zeroFockTest ι q) F (-1)) α=shiftedTestForm K F α := by
  have hp:shiftedTestForm K (testCombine (zeroFockTest ι q) F 1) α=shiftedTestForm K F α:=
    shifted_test_form_eq_of_values K _ _ α (by intro n p; simp [testCombine,combinePhysicalSectorTest,zeroFockTest,zeroPhysicalSectorTest])
  have h:=shifted_test_form_interpolate K (zeroFockTest ι q) F α 1
  rw [hp,shifted_test_form_zero K α hα] at h
  unfold quadInterpolate at h
  linarith only [h]

theorem shifted_test_form_difference {q:ℕ}(K:ℕ)(F G:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    |shiftedTestForm K F α-shiftedTestForm K G α|≤
      √(shiftedTestForm K (testCombine F G (-1)) α)*√(shiftedTestForm K (testCombine F G 1) α) := by
  let U:=testCombine F G (-1)
  let V:=testCombine F G 1
  have hp:shiftedTestForm K (testCombine U V 1) α=4*shiftedTestForm K F α:=by
    rw [←shifted_test_form_double K F α hα]
    apply shifted_test_form_eq_of_values
    intro n p
    simp [U,V,testCombine,combinePhysicalSectorTest,sub_eq_add_neg]
    abel
  have hm:shiftedTestForm K (testCombine U V (-1)) α=4*shiftedTestForm K G α:=by
    rw [←shifted_test_form_double K G α hα,←shifted_test_form_neg K (testCombine G G 1) α hα]
    apply shifted_test_form_eq_of_values
    intro n p
    simp [U,V,testCombine,combinePhysicalSectorTest,zeroFockTest,zeroPhysicalSectorTest,sub_eq_add_neg,neg_add]
    abel
  have h:=shifted_test_form_polar_Cauchy K U V α hα
  rw [hp,hm,show (4*shiftedTestForm K F α-4*shiftedTestForm K G α)/4=shiftedTestForm K F α-shiftedTestForm K G α by ring] at h
  exact h

theorem shifted_test_form_plus_le {q:ℕ}(K:ℕ)(F G:∀ n,PhysicalSectorTest ι q n)(α:ℝ)(hα:0≤α):
    shiftedTestForm K (testCombine F G 1) α≤2*(shiftedTestForm K F α+shiftedTestForm K G α):=by
  have h:=shifted_test_form_interpolate K F G α 1
  unfold quadInterpolate at h
  linarith only [h,shifted_test_form_nonneg K (testCombine F G (-1)) α hα]

end NeutralFrohlichFock
