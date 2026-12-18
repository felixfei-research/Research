import GWNoACVariance

open scoped BigOperators
open Function Finset
noncomputable section
namespace GWNoAC

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Words : ℕ→Type
  | 0 => Unit
  | n+1 => Fin 3 × Words n

instance instWordsFintype (n : ℕ) : Fintype (Words n) := by
  induction n with
  | zero => unfold Words; infer_instance
  | succ n h => unfold Words; infer_instance
instance instWordsDecidableEq (n : ℕ) : DecidableEq (Words n) := by
  induction n with
  | zero => unfold Words; infer_instance
  | succ n h => unfold Words; infer_instance

def weight (w : Fin 3→ℝ) : (n : ℕ)→Words n→ℝ
  | 0,_ => 1
  | n+1,v => w v.1*weight w n v.2

def action (T : Fin 3→F→ₗ[ℝ] F) : (n : ℕ)→Words n→F→F
  | 0,_,x => x
  | n+1,v,x => T v.1 (action T n v.2 x)

def averageOperator (w : Fin 3→ℝ) (T : Fin 3→F→ₗ[ℝ] F) (x : F) : F :=
  ∑ i,w i • T i x

theorem sum_weight (w : Fin 3→ℝ) (hOne : ∑ i,w i=1) (n : ℕ) :
    ∑ v : Words n,weight w n v = 1 := by
  induction n with
  | zero => simp [weight,Words,instWordsFintype]
  | succ n ih =>
    change (∑ v : Fin 3×Words n,w v.1*weight w n v.2)=1
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum,ih,mul_one]
    exact hOne

theorem weight_nonneg (w : Fin 3→ℝ) (hw : ∀ i,0≤w i) (n : ℕ) (v : Words n) :
    0≤weight w n v := by
  induction n with
  | zero => simp [weight]
  | succ n ih => exact mul_nonneg (hw _) (ih v.2)

theorem action_contract (T : Fin 3→F→ₗ[ℝ] F) (hT : ∀ i x,‖T i x‖≤‖x‖)
    (n : ℕ) (v : Words n) (x : F) : ‖action T n v x‖≤‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => exact (hT _ _).trans (ih v.2)

theorem average_iterate (w : Fin 3→ℝ) (T : Fin 3→F→ₗ[ℝ] F) (n : ℕ) (x : F) :
    avg (weight w n) (fun v=>action T n v x) = (averageOperator w T)^[n] x := by
  induction n with
  | zero =>
    simp [avg,weight,action,Words,instWordsFintype]
  | succ n ih =>
    change (∑ v : Fin 3×Words n,(w v.1*weight w n v.2) • T v.1 (action T n v.2 x))=_
    rw [Fintype.sum_prod_type,iterate_succ_apply',←ih]
    simp [averageOperator,avg,map_sum,map_smul,mul_smul,Finset.smul_sum]

def zeroWord : (n : ℕ)→Words n
  | 0 => ()
  | n+1 => (0,zeroWord n)

def leftWord (n : ℕ) : Words (n+1) := (1,zeroWord n)

def rightWord : (n : ℕ)→Words (n+1)
  | 0 => (1,())
  | n+1 => (0,rightWord n)

theorem zero_weight (w : Fin 3→ℝ) (n : ℕ) : weight w n (zeroWord n)=(w 0)^n := by
  induction n with
  | zero => simp [weight,zeroWord]
  | succ n ih => simp [weight,zeroWord,ih,pow_succ',Nat.succ_eq_add_one]

theorem left_weight (w : Fin 3→ℝ) (n : ℕ) :
    weight w (n+1) (leftWord n)=(w 0)^n*w 1 := by
  simp [leftWord,weight,zero_weight,mul_comm]

theorem right_weight (w : Fin 3→ℝ) (n : ℕ) :
    weight w (n+1) (rightWord n)=(w 0)^n*w 1 := by
  induction n with
  | zero => simp [weight,rightWord]
  | succ n ih =>
    change w 0*weight w (n+1) (rightWord n) = w 0^(n+1)*w 1
    rw [ih,pow_succ',mul_assoc]

theorem right_ne_zero (n : ℕ) : rightWord n≠zeroWord (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => exact fun h=>ih (congrArg Prod.snd h)

theorem left_ne_zero (n : ℕ) : leftWord n≠zeroWord (n+1) := by
  intro h
  have hh : (1:Fin 3)=0 := congrArg Prod.fst h
  contradiction

theorem left_ne_right (n : ℕ) : leftWord (n+1)≠rightWord (n+1) := by
  intro h
  have hh : (1:Fin 3)=0 := congrArg Prod.fst h
  contradiction

theorem zero_action (T : Fin 3→F→ₗ[ℝ] F) (n : ℕ) (x : F) :
    action T n (zeroWord n) x = (T 0)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact congrArg (T 0) ih

theorem left_action (T : Fin 3→F→ₗ[ℝ] F) (n : ℕ) (x : F) :
    action T (n+1) (leftWord n) x=T 1 ((T 0)^[n] x) := by
  change T 1 (action T n (zeroWord n) x)=_
  rw [zero_action]

theorem right_action (T : Fin 3→F→ₗ[ℝ] F) (n : ℕ) (x : F) :
    action T (n+1) (rightWord n) x=(T 0)^[n] (T 1 x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact congrArg (T 0) ih

theorem average_labeled_pairs (w : Fin 3→ℝ) (T : Fin 3→F→ₗ[ℝ] F) (hOne : ∑ i,w i=1)
    (hw : ∀ i,0≤w i) (h0 : 0<w 0) (h1 : 0<w 1) (hT : ∀ i x,‖T i x‖≤‖x‖)
    (n : ℕ) (hn : 0<n) (x : F) :
    ‖(averageOperator w T)^[n+1] x‖^2 + ((w 0)^(2*n+1)*w 1/2)*
      (‖(T 0)^[n+1] x-T 1 ((T 0)^[n] x)‖^2+
       ‖(T 0)^[n+1] x-(T 0)^[n] (T 1 x)‖^2) ≤ ‖x‖^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let i := zeroWord (m+2)
  let j := leftWord (m+1)
  let k := rightWord (m+1)
  let f := fun v : Words (m+2)=>action T (m+2) v x
  let g := weight w (m+2)
  have h := two_pair_variance g f (sum_weight w hOne _) (weight_nonneg w hw _) i j k
    (left_ne_zero _).symm (right_ne_zero _).symm (left_ne_right _)
    (by dsimp [g,i]; rw [zero_weight]; positivity)
    (by dsimp [g,j]; rw [left_weight]; positivity)
    (by dsimp [g,j,k]; rw [left_weight,right_weight])
    ‖x‖ (norm_nonneg _) (fun v=>action_contract T hT _ v x)
  simp only [g,f,i,j,k,average_iterate,zero_weight,left_weight,right_weight,zero_action,left_action,right_action] at h
  have he : w 0^(m+2)*(w 0^(m+1)*w 1)=w 0^(2*(m+1)+1)*w 1 := by
    rw [←mul_assoc,←pow_add]; congr 2; omega
  simpa only [Nat.succ_eq_add_one,he] using h

#print axioms average_labeled_pairs
end GWNoAC
