import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section
abbrev X4 := Fin 4 → ℕ

def lev (x:X4) : ℕ := ∑ i, x i

def shell (k:ℕ) : Finset X4 :=
  (Finset.univ.image (fun f : Fin 4 → Fin (k+1) => fun i => (f i).val)).filter (fun x => lev x=k)

theorem mem_shell (x:X4) (k:ℕ) : x∈shell k ↔ lev x=k := by
  classical
  simp only [shell,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · exact And.right
  · intro hk
    refine ⟨⟨fun i => ⟨x i, ?_⟩,rfl⟩,hk⟩
    have h := Finset.single_le_sum (f:=x) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (hk ▸ h)

def inc (x:X4) (i:Fin 4) : X4 := x + Pi.single i 1

def dec (x:X4) (i:Fin 4) : X4 := x - Pi.single i 1

theorem lev_inc (x:X4) (i:Fin 4) : lev (inc x i)=lev x+1 := by
  simp [lev,inc,Pi.add_apply,Finset.sum_add_distrib,Pi.single_apply]

theorem dec_inc (x:X4) (i:Fin 4) : dec (inc x i) i=x := by
  ext j
  simp [dec,inc,Pi.add_apply,Pi.sub_apply,Pi.single_apply]

theorem inc_dec (x:X4) (i:Fin 4) (h:0<x i) : inc (dec x i) i=x := by
  ext j
  by_cases hij:j=i
  · subst j
    simp [dec,inc,Pi.add_apply,Pi.sub_apply,Pi.single_apply]
    omega
  · simp [dec,inc,Pi.add_apply,Pi.sub_apply,Pi.single_apply,hij]

theorem lev_dec (x:X4) (i:Fin 4) (h:0<x i) : lev (dec x i)+1=lev x := by
  rw [←lev_inc,inc_dec x i h]

def w (k:ℕ) : ℝ := 6/((k+1:ℝ)*(k+2)*(k+3))

def flow (k:ℕ) (x:X4) (i:Fin 4) : ℝ := w k*((x i:ℝ)+1)/(k+4)

theorem w_nonneg (k:ℕ) : 0≤w k := by unfold w; positivity

theorem flow_nonneg (k:ℕ) (x:X4) (i:Fin 4) : 0≤flow k x i := by
  unfold flow
  exact div_nonneg (mul_nonneg (w_nonneg _) (by positivity)) (by positivity)

theorem flow_out (k:ℕ) (x:X4) (hx:x∈shell k) : ∑ i, flow k x i=w k := by
  have h := (mem_shell x k).mp hx
  have hcast : ∑ i, (x i:ℝ)=(k:ℝ) := by exact_mod_cast h
  unfold flow
  rw [←Finset.sum_div,←Finset.mul_sum,Finset.sum_add_distrib,hcast]
  simp
  field_simp

theorem flow_in (k:ℕ) (y:X4) (hy:y∈shell (k+1)) :
    (∑ i, if 0<y i then flow k (dec y i) i else 0)=w (k+1) := by
  have h := (mem_shell y (k+1)).mp hy
  have hcast : ∑ i, (y i:ℝ)=((k:ℝ)+1) := by exact_mod_cast h
  have eq : ∀ i:Fin 4, (if 0<y i then flow k (dec y i) i else 0)=w k*(y i:ℝ)/(k+4) := by
    intro i
    by_cases hi:0<y i
    · simp [hi,flow,dec,Pi.sub_apply,Pi.single_apply]
    · have hzero:y i=0:=by omega
      simp [hi,hzero]
  simp_rw [eq]
  rw [←Finset.sum_div,←Finset.mul_sum,hcast]
  unfold w
  push_cast
  field_simp
  ring

theorem shell0 : shell 0={0} := by
  ext x
  rw [mem_shell]
  simp only [mem_singleton]
  constructor
  · intro h
    ext i
    have ht:=Finset.single_le_sum (f:=x) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    change x i ≤ lev x at ht
    simp [h] at ht
    exact ht
  · rintro rfl
    simp [lev]

theorem flow_push_i (k:ℕ) (i:Fin 4) (u:X4→ℝ) :
    ∑ x∈shell k, flow k x i*u (inc x i) =
    ∑ y∈(shell (k+1)).filter (fun y=>0<y i), flow k (dec y i) i*u y := by
  apply Finset.sum_bij' (fun x _=>inc x i) (fun y _=>dec y i)
  · intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨(mem_shell _ _).mpr ?_,?_⟩
    · rw [lev_inc,(mem_shell _ _).mp hx]
    · simp [inc,Pi.add_apply]
  · intro y hy
    obtain ⟨hs,hi⟩:=Finset.mem_filter.mp hy
    apply (mem_shell _ _).mpr
    have h:=lev_dec y i hi
    rw [(mem_shell _ _).mp hs] at h
    omega
  · intro x hx
    exact dec_inc x i
  · intro y hy
    exact inc_dec y i (Finset.mem_filter.mp hy).2
  · intro x hx
    rw [dec_inc]

theorem flow_push (k:ℕ) (u:X4→ℝ) :
    ∑ x∈shell k, ∑ i, flow k x i*u (inc x i)=
    ∑ y∈shell (k+1), w (k+1)*u y := by
  rw [Finset.sum_comm]
  simp_rw [flow_push_i,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [←flow_in k y hy,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp_all

def shellMean (k:ℕ) (u:X4→ℝ) : ℝ := ∑ x∈shell k, w k*u x

theorem shellMean0 (u:X4→ℝ) : shellMean 0 u=u 0 := by
  rw [shellMean,shell0,Finset.sum_singleton]
  norm_num [w]

theorem shellMean_one (k:ℕ) : shellMean k (fun _=>1)=1 := by
  induction k with
  | zero => exact shellMean0 _
  | succ k ih =>
    rw [shellMean,←flow_push k (fun _=>1)]
    simp only [mul_one]
    calc
      _ = ∑ x∈shell k, w k := Finset.sum_congr rfl (fun x hx=>flow_out k x hx)
      _ = shellMean k (fun _=>1) := by simp [shellMean]
      _ = 1 := ih

theorem flow_le_w (k:ℕ) (x:X4) (hx:x∈shell k) (i:Fin 4) : flow k x i≤w k := by
  have hi : x i≤k := by
    have h:=Finset.single_le_sum (f:=x) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    change x i≤lev x at h
    rwa [(mem_shell _ _).mp hx] at h
  unfold flow
  apply (div_le_iff₀ (by positivity : 0<(k:ℝ)+4)).mpr
  apply mul_le_mul_of_nonneg_left _ (w_nonneg _)
  exact_mod_cast (show x i+1≤k+4 by omega)

theorem shellFlowEnergy (k:ℕ) : ∑ x∈shell k, ∑ i, flow k x i^2≤w k := by
  calc
    _ ≤ ∑ x∈shell k, ∑ i, w k*flow k x i := by
      apply Finset.sum_le_sum; intro x hx
      apply Finset.sum_le_sum; intro i hi
      simpa [pow_two] using mul_le_mul_of_nonneg_right (flow_le_w k x hx i) (flow_nonneg k x i)
    _ = w k*shellMean k (fun _=>1) := by
      simp only [shellMean,mul_one]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x hx
      rw [←Finset.mul_sum,flow_out k x hx]
    _ = _ := by rw [shellMean_one,mul_one]

theorem w_sum_bound (N:ℕ) : ∑ k∈Finset.range N, w k≤6 := by
  calc
    _ ≤ ∑ k∈Finset.range N, (6*((1:ℝ)/(k+1)-1/(k+2))) := by
      apply Finset.sum_le_sum; intro k hk
      have h₁:0<(k:ℝ)+1:=by positivity
      have h₂:0<(k:ℝ)+2:=by positivity
      have h₃:0<(k:ℝ)+3:=by positivity
      unfold w
      have he:6*((1:ℝ)/(k+1)-1/(k+2))=6/((k+1:ℝ)*(k+2)) := by field_simp; ring
      rw [he]
      apply (div_le_div_iff₀ (mul_pos (mul_pos h₁ h₂) h₃) (mul_pos h₁ h₂)).mpr
      nlinarith [mul_nonneg (show 0≤(k:ℝ) by positivity) (mul_nonneg h₁.le h₂.le)]
    _ = 6*((1:ℝ)/(0+1)-1/(N+1)) := by
      rw [←Finset.mul_sum]
      congr 1
      simpa [Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num] using Finset.sum_range_sub' (fun k:ℕ=>(1:ℝ)/((k:ℝ)+1)) N
    _ ≤ 6 := by norm_num; positivity

theorem shellMean_diff (k:ℕ) (u:X4→ℝ) :
    ∑ x∈shell k, ∑ i, flow k x i*(u x-u (inc x i))=shellMean k u-shellMean (k+1) u := by
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [flow_push]
  congr 1
  unfold shellMean
  apply Finset.sum_congr rfl; intro x hx
  rw [←Finset.sum_mul,flow_out k x hx]

def edges (N:ℕ) := (Finset.range N).sigma (fun k=>(shell k).sigma (fun _=> (Finset.univ:Finset (Fin 4))))

theorem pointCapacity4 (u:X4→ℝ) (N:ℕ) (hz:∀ x∈shell N, u x=0) :
    u 0^2≤6*(∑ k∈Finset.range N, ∑ x∈shell k, ∑ i, (u x-u (inc x i))^2) := by
  have hzero : shellMean N u=0 := by
    unfold shellMean
    exact Finset.sum_eq_zero (fun x hx=>by rw [hz x hx,mul_zero])
  have heq : ∑ k∈Finset.range N, ∑ x∈shell k, ∑ i, flow k x i*(u x-u (inc x i))=u 0 := by
    simp_rw [shellMean_diff]
    rw [Finset.sum_range_sub',shellMean0,hzero,sub_zero]
  have hf : ∑ k∈Finset.range N, ∑ x∈shell k, ∑ i, flow k x i^2≤6 :=
    (Finset.sum_le_sum (fun k _=>shellFlowEnergy k)).trans (w_sum_bound N)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (edges N)
    (fun e=>flow e.1 e.2.1 e.2.2) (fun e=>u e.2.1-u (inc e.2.1 e.2.2))
  simp only [edges,Finset.sum_sigma] at hs
  rw [heq] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hf (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _))

#print axioms pointCapacity4
#print axioms flow_push
#print axioms shellMean_one
#print axioms mem_shell
#print axioms flow_out
#print axioms flow_in
end
end ASEPTwoPin
