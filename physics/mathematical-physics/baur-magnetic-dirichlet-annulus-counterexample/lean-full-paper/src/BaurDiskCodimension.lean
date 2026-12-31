import BaurDiskPuncturedLower
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal BigOperators
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurSmoothCombination {n:ℕ} (F:Fin n→ℂ→ℂ) (c:Fin n→ℂ) : ℂ→ℂ :=
  ∑ i,c i • F i

theorem baur_mode_coeff_smul {f:ℂ→ℂ} (c:ℂ) (m:ℤ) (r:ℝ):
    baurModeCoeff (c•f) m r=c*baurModeCoeff f m r := by
  unfold baurModeCoeff baurPolar
  exact baur_circle_coeff_mul_const c m

theorem baur_mode_coeff_add {f g:ℂ→ℂ} (hf:Continuous f) (hg:Continuous g) (m:ℤ) (r:ℝ):
    baurModeCoeff (f+g) m r=baurModeCoeff f m r+baurModeCoeff g m r := by
  unfold baurModeCoeff baurPolar
  exact baur_circle_coeff_add ((baur_polar_cont hf).comp (continuous_const.prodMk continuous_id))
    ((baur_polar_cont hg).comp (continuous_const.prodMk continuous_id)) m

theorem baur_mode_coeff_finset_sum {ι:Type*} (s:Finset ι) (F:ι→ℂ→ℂ)
    (h:∀ i∈s,Continuous (F i)) (m:ℤ) (r:ℝ):
    baurModeCoeff (∑ i∈s,F i) m r=∑ i∈s,baurModeCoeff (F i) m r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold baurModeCoeff baurPolar
    exact baur_circle_coeff_zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have hscont : Continuous (∑ i∈s,F i) := by
      convert continuous_finset_sum s (fun i hi=>h i (Finset.mem_insert_of_mem hi)) using 1
      funext z
      rw [Finset.sum_apply]
    rw [baur_mode_coeff_add (h a (Finset.mem_insert_self _ _)) hscont]
    rw [ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))]

theorem baur_finset_smooth_sum {ι:Type*} (s:Finset ι) (F:ι→ℂ→ℂ) (h:∀ i∈s,ContDiff ℝ 2 (F i)) :
    ContDiff ℝ 2 (∑ i∈s,F i) := by
  convert ContDiff.sum (s:=s) (fun i hi=>h i hi) using 1
  funext z
  rw [Finset.sum_apply]

theorem baur_finset_compact_sum {ι:Type*} (s:Finset ι) (F:ι→ℂ→ℂ) (h:∀ i∈s,HasCompactSupport (F i)) :
    HasCompactSupport (∑ i∈s,F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0:ℂ→ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

theorem baur_const_smul_smooth {f:ℂ→ℂ} (h:ContDiff ℝ 2 f) (c:ℂ):ContDiff ℝ 2 (c•f) := contDiff_const.mul h

theorem baur_smooth_combination_smooth {n:ℕ} (F:Fin n→ℂ→ℂ) (c:Fin n→ℂ)
    (h:∀ i,ContDiff ℝ 2 (F i)):
    ContDiff ℝ 2 (baurSmoothCombination F c) := by
  unfold baurSmoothCombination
  exact baur_finset_smooth_sum Finset.univ (fun i=>c i • F i) (fun i _=>baur_const_smul_smooth (h i) (c i))

theorem baur_smooth_combination_compact {n:ℕ} (F:Fin n→ℂ→ℂ) (c:Fin n→ℂ)
    (h:∀ i,HasCompactSupport (F i)):HasCompactSupport (baurSmoothCombination F c) := by
  unfold baurSmoothCombination
  exact baur_finset_compact_sum Finset.univ (fun i=>c i•F i) (fun i _=>(h i).smul_left)

theorem baur_smooth_combination_zero {n:ℕ} (F:Fin n→ℂ→ℂ) (c:Fin n→ℂ)
    (z:ℂ) (h:∀ i,F i z=0):baurSmoothCombination F c z=0 := by
  simp [baurSmoothCombination,Finset.sum_apply,h]

theorem baur_smooth_combination_graph {n:ℕ} (F:Fin n→ℂ→ℂ) (c:Fin n→ℂ)
    (h:∀ i,ContDiff ℝ 2 (F i)) (hc:∀ i,HasCompactSupport (F i)) (B:ℝ):
    baurMagGraph B (baurSmoothCombination F c)=∑ i,c i • baurMagGraph B (F i) := by
  unfold baurSmoothCombination
  classical
  have H(s:Finset (Fin n)):baurMagGraph B (∑ i∈s,c i • F i)=∑ i∈s,c i • baurMagGraph B (F i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have E:=baur_mag_graph_smul (f:=0) contDiff_const HasCompactSupport.zero B 0
      simpa using E
    | insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      have hs : ContDiff ℝ 2 (∑ i∈s,c i•F i) := baur_finset_smooth_sum s (fun i=>c i•F i) (fun i _=>baur_const_smul_smooth (h i) (c i))
      have hsc : HasCompactSupport (∑ i∈s,c i•F i) := baur_finset_compact_sum s (fun i=>c i•F i) (fun i _=>(hc i).smul_left)
      have hac : HasCompactSupport (c a • F a) := (hc a).smul_left
      rw [baur_mag_graph_add (baur_const_smul_smooth (h a) (c a)) hs hac hsc B,baur_mag_graph_smul (h a) (hc a) B,ih]
  exact H Finset.univ

def baurNodalMap (B:ℝ) (k:ℕ) (F:Fin (k+1)→ℂ→ℂ):
    (Fin (k+1)→ℂ)→ₗ[ℂ](Fin k→ℂ) where
  toFun c j:=∑ i,c i*baurModeCoeff (F i) (j.val:ℤ) (actualRadius B (actualDiskNode j.val))
  map_add' c d:=by funext j;simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a c:=by funext j;simp [Finset.mul_sum,mul_assoc]

theorem baur_nodal_map_nonzero_kernel (B:ℝ) (k:ℕ) (F:Fin (k+1)→ℂ→ℂ):
    ∃ c:Fin (k+1)→ℂ,c≠0 ∧ baurNodalMap B k F c=0 := by
  let P:=baurNodalMap B k F
  by_contra h
  have hi:Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro c hc
    by_contra hn
    exact h ⟨c,hn,hc⟩
  have hr:=LinearMap.finrank_range_of_inj hi
  have hh:=Submodule.finrank_le (LinearMap.range P)
  have h1:Module.finrank ℂ (Fin (k+1)→ℂ)=k+1:=by simp
  have h2:Module.finrank ℂ (Fin k→ℂ)=k:=by simp
  rw [hr,h1,h2] at hh
  omega

theorem baur_disk_punctured_n_plane_obstruction (B:ℝ) (hB:0<B) (k:ℕ) {β ν:ℝ}
    (E:ActualPositiveRadialEigen k β ν) (hν:ν≤1) (hE:E.v=baurKummer k ν)
    {a b:ℝ} (ha:0<a) (hab:a≤b) (hb:b<β) (F:Fin (k+1)→ℂ→ℂ)
    (hf:∀ i,ContDiff ℝ 2 (F i)) (hc:∀ i,HasCompactSupport (F i))
    (hL:∀ (i:Fin (k+1)) (z:ℂ),‖z‖≤actualRadius B a→F i z=0)
    (hR:∀ (i:Fin (k+1)) (z:ℂ),actualRadius B b≤‖z‖→F i z=0):
    ∃ c:Fin (k+1)→ℂ,c≠0 ∧
      (B+2*B*ν)*baurMagMass (∑ i,c i • baurMagGraph B (F i))≤
        baurMagEnergy (∑ i,c i • baurMagGraph B (F i)) := by
  obtain ⟨c,hc0,hker⟩:=baur_nodal_map_nonzero_kernel B k F
  refine ⟨c,hc0,?_⟩
  rw [←baur_smooth_combination_graph F c hf hc B]
  apply baur_disk_graph_punctured_lower B hB k E hν hE ha hab hb
    (baur_smooth_combination_smooth F c hf) (baur_smooth_combination_compact F c hc)
    (fun z hz=>baur_smooth_combination_zero F c z (fun i=>hL i z hz))
    (fun z hz=>baur_smooth_combination_zero F c z (fun i=>hR i z hz))
  intro j
  unfold baurSmoothCombination
  rw [baur_mode_coeff_finset_sum Finset.univ (fun i=>c i•F i) (fun i _=>(baur_const_smul_smooth (hf i) (c i)).continuous)]
  simp_rw [baur_mode_coeff_smul]
  exact congrFun hker j

#print axioms baur_smooth_combination_graph
#print axioms baur_nodal_map_nonzero_kernel
#print axioms baur_disk_punctured_n_plane_obstruction
end BaurAnnulus
