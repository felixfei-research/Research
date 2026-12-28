import RubinsteinDukeRangeIntervalCover
open Finset
namespace RubinsteinDuke

noncomputable def rdSignWordExpectation {A:Type*} [Field A]:ℕ→(List Bool→A)→A
 | 0,F=>F []
 | k+1,F=>(rdSignWordExpectation k (fun as=>F (false::as))+rdSignWordExpectation k (fun as=>F (true::as)))/2

def rdSign (x:Bool):ℤ:=if x then 1 else -1

def rdSignWordTotal:List Bool→ℤ
 | []=>0
 | a::as=>rdSign a+rdSignWordTotal as

theorem rd_sign_word_constant {A:Type*}[Field A][CharZero A](k:ℕ)(c:A):
    rdSignWordExpectation k (fun _=>c)=c:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [rdSignWordExpectation,ih]

theorem rd_sign_word_add {A:Type*}[Field A](k:ℕ)(F G:List Bool→A):
    rdSignWordExpectation k (fun as=>F as+G as)=rdSignWordExpectation k F+rdSignWordExpectation k G:=by
  induction k generalizing F G with
  | zero=>rfl
  | succ k ih=>simp only [rdSignWordExpectation,ih];ring

theorem rd_sign_word_smul {A:Type*}[Field A](k:ℕ)(c:A)(F:List Bool→A):
    rdSignWordExpectation k (fun as=>c*F as)=c*rdSignWordExpectation k F:=by
  induction k generalizing F with
  | zero=>rfl
  | succ k ih=>simp only [rdSignWordExpectation,ih];ring

theorem rd_sign_word_mono (k:ℕ)(F G:List Bool→ℝ)(h:∀ as,as.length=k→F as≤G as):
    rdSignWordExpectation k F≤rdSignWordExpectation k G:=by
  induction k generalizing F G with
  | zero=>exact h [] rfl
  | succ k ih=>
    simp only [rdSignWordExpectation]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih _ _ (fun as ha=>h _ (by simp [ha])))
      (ih _ _ (fun as ha=>h _ (by simp [ha])))) (by norm_num)

theorem rd_sign_word_append (k l:ℕ)(F:List Bool→ℂ):
    rdSignWordExpectation (k+l) F=rdSignWordExpectation k (fun xs=>rdSignWordExpectation l (fun ys=>F (xs++ys))):=by
  induction k generalizing F with
  | zero=>simp [rdSignWordExpectation]
  | succ k ih=>rw [Nat.succ_add];simp [rdSignWordExpectation,ih]

theorem rd_sign_word_append_real (k l:ℕ)(F:List Bool→ℝ):
    rdSignWordExpectation (k+l) F=rdSignWordExpectation k (fun xs=>rdSignWordExpectation l (fun ys=>F (xs++ys))):=by
  induction k generalizing F with
  | zero=>simp [rdSignWordExpectation]
  | succ k ih=>rw [Nat.succ_add];simp [rdSignWordExpectation,ih]

theorem rd_sign_word_total_append (xs ys:List Bool):
    rdSignWordTotal (xs++ys)=rdSignWordTotal xs+rdSignWordTotal ys:=by
  induction xs with
  | nil=>simp [rdSignWordTotal]
  | cons x xs ih=>simp [rdSignWordTotal,ih,add_assoc]

theorem rd_sign_word_first (k:ℕ):
    rdSignWordExpectation k (fun as=>(rdSignWordTotal as:ℝ))=0:=by
  induction k with
  | zero=>simp [rdSignWordExpectation,rdSignWordTotal]
  | succ k ih=>
    simp only [rdSignWordExpectation,rdSignWordTotal,rdSign,Bool.false_eq_true,if_false,if_true,Int.cast_add,Int.cast_neg,Int.cast_one]
    rw [rd_sign_word_add,rd_sign_word_add,rd_sign_word_constant,rd_sign_word_constant,ih];ring

theorem rd_sign_word_second (k:ℕ):
    rdSignWordExpectation k (fun as=>(rdSignWordTotal as:ℝ)^2)=(k:ℝ):=by
  induction k with
  | zero=>simp [rdSignWordExpectation,rdSignWordTotal]
  | succ k ih=>
    simp only [rdSignWordExpectation,rdSignWordTotal,rdSign,Bool.false_eq_true,if_false,if_true,Int.cast_add,Int.cast_neg,Int.cast_one]
    rw [show (fun as:List Bool=>(-1+(rdSignWordTotal as:ℝ))^2)=
      (fun as=>(rdSignWordTotal as:ℝ)^2+(-2)*(rdSignWordTotal as:ℝ)+1) by funext as;ring,
      show (fun as:List Bool=>(1+(rdSignWordTotal as:ℝ))^2)=
      (fun as=>(rdSignWordTotal as:ℝ)^2+2*(rdSignWordTotal as:ℝ)+1) by funext as;ring]
    simp only [rd_sign_word_add,rd_sign_word_smul,rd_sign_word_first,ih,rd_sign_word_constant,Nat.cast_add,Nat.cast_one]
    ring

-- Finite centered third and fourth moments.
theorem rd_sign_word_third (k:ℕ):
    rdSignWordExpectation k (fun as=>(rdSignWordTotal as:ℝ)^3)=0:=by
  induction k with
  | zero=>simp [rdSignWordExpectation,rdSignWordTotal]
  | succ k ih=>
    simp only [rdSignWordExpectation,rdSignWordTotal,rdSign,Bool.false_eq_true,if_false,if_true,Int.cast_add,Int.cast_neg,Int.cast_one]
    rw [show (fun as:List Bool=>(-1+(rdSignWordTotal as:ℝ))^3)=
      (fun as=>(rdSignWordTotal as:ℝ)^3+(-3)*(rdSignWordTotal as:ℝ)^2+3*(rdSignWordTotal as:ℝ)+(-1)) by funext as;ring,
      show (fun as:List Bool=>(1+(rdSignWordTotal as:ℝ))^3)=
      (fun as=>(rdSignWordTotal as:ℝ)^3+3*(rdSignWordTotal as:ℝ)^2+3*(rdSignWordTotal as:ℝ)+1) by funext as;ring]
    simp only [rd_sign_word_add,rd_sign_word_smul,rd_sign_word_first,rd_sign_word_second,ih,rd_sign_word_constant]
    ring

theorem rd_sign_word_fourth (k:ℕ):
    rdSignWordExpectation k (fun as=>(rdSignWordTotal as:ℝ)^4)=3*(k:ℝ)^2-2*(k:ℝ):=by
  induction k with
  | zero=>simp [rdSignWordExpectation,rdSignWordTotal]
  | succ k ih=>
    simp only [rdSignWordExpectation,rdSignWordTotal,rdSign,Bool.false_eq_true,if_false,if_true,Int.cast_add,Int.cast_neg,Int.cast_one]
    rw [show (fun as:List Bool=>(-1+(rdSignWordTotal as:ℝ))^4)=
      (fun as=>(rdSignWordTotal as:ℝ)^4+(-4)*(rdSignWordTotal as:ℝ)^3+6*(rdSignWordTotal as:ℝ)^2+(-4)*(rdSignWordTotal as:ℝ)+1) by funext as;ring,
      show (fun as:List Bool=>(1+(rdSignWordTotal as:ℝ))^4)=
      (fun as=>(rdSignWordTotal as:ℝ)^4+4*(rdSignWordTotal as:ℝ)^3+6*(rdSignWordTotal as:ℝ)^2+4*(rdSignWordTotal as:ℝ)+1) by funext as;ring]
    simp only [rd_sign_word_add,rd_sign_word_smul,rd_sign_word_first,rd_sign_word_second,rd_sign_word_third,ih,rd_sign_word_constant,Nat.cast_add,Nat.cast_one]
    ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_sign_word_append
#print axioms RubinsteinDuke.rd_sign_word_second
#print axioms RubinsteinDuke.rd_sign_word_fourth
