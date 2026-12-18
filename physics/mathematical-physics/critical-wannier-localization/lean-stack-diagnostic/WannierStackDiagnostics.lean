import WannierTiles
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Data.List.GetD
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
open Filter Set
open scoped BigOperators Topology

namespace WannierStackDiagnostics
open WannierTiles

def M (j : ℕ) : ℤ := (4:ℤ)^j

theorem M_pos (j : ℕ) : 0<M j := by unfold M; positivity
theorem M_succ (j : ℕ) : M (j+1)=4*M j := by unfold M; rw [pow_succ,mul_comm]
theorem M_add (j k : ℕ) : M (j+k)=M j*M k := by unfold M; rw [pow_add]
theorem M_mono : Monotone M := by
  intro a b h
  exact pow_le_pow_right₀ (by decide) h

def window (j : ℕ) : List Sign := tile j .minus ++ tile j .plus
def fits (j : ℕ) (n : ℤ) : Prop := -M j ≤ n ∧ n < M j
def windowLetter (j : ℕ) (n : ℤ) : Sign := (window j).getD (n+M j).toNat .plus

theorem fits_mono {j k : ℕ} (h : j≤k) {n : ℤ} (hn : fits j n) : fits k n := by
  exact ⟨(neg_le_neg (M_mono h)).trans hn.1,hn.2.trans_le (M_mono h)⟩

theorem M_ge_succ (j : ℕ) : (j:ℤ)+1≤M j := by
  induction j with
  | zero => decide
  | succ j ih => rw [M_succ]; push_cast; linarith [M_pos j]

theorem exists_fits (n : ℤ) : ∃ j, fits j n := by
  refine ⟨n.natAbs,?_⟩
  have h := M_ge_succ n.natAbs
  have h' := (Int.le_natAbs (a := n))
  have h'' : -(n.natAbs:ℤ)≤n := (abs_le.1 (show |n|≤n.natAbs by simp)).1
  exact ⟨by linarith,by linarith⟩

theorem window_length (j : ℕ) : (window j).length=2*4^j := by
  simp [window,tile_length,two_mul]

theorem window_embed (j : ℕ) : ∃ A B : List Sign,
    window (j+1)=A++window j++B ∧ A.length=3*4^j := by
  obtain ⟨A,hA⟩ := left_nesting j
  obtain ⟨B,hB⟩ := right_nesting j
  refine ⟨A,B,by rw [window,hA,hB]; simp [window,List.append_assoc],?_⟩
  have hlen := congrArg List.length hA
  simp only [tile_length,List.length_append,pow_succ] at hlen
  omega

theorem getD_left (a b : List Sign) (n : ℕ) (h : n<a.length) :
    (a++b).getD n .plus=a.getD n .plus := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem getD_right (a b : List Sign) (n : ℕ) (h : a.length≤n) :
    (a++b).getD n .plus=b.getD (n-a.length) .plus := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right h]

theorem window_step (j : ℕ) (n : ℤ) (he : fits j n) :
    windowLetter (j+1) n=windowLetter j n := by
  obtain ⟨a,b,hwin,ha⟩ := window_embed j
  have hlow : 0≤n+M j := by linarith [he.1]
  have hlow' : 0≤n+M (j+1) := by linarith [(fits_mono (Nat.le_succ j) he).1]
  have hM : (a.length:ℤ)=3*M j := by unfold M; exact_mod_cast ha
  have hi : (n+M (j+1)).toNat = a.length+(n+M j).toNat := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hlow,Int.toNat_of_nonneg hlow',M_succ]
    omega
  have hj : (n+M j).toNat < (window j).length := by
    have hh : n+M j < (window j).length := by rw [window_length]; push_cast; change n+M j<2*M j; linarith [he.2]
    exact_mod_cast (show ((n+M j).toNat:ℤ)<(window j).length by simpa [Int.toNat_of_nonneg hlow] using hh)
  unfold windowLetter
  rw [hwin,hi,List.append_assoc,getD_right a (window j++b) _ (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact getD_left _ _ _ hj

theorem window_coherent {j k : ℕ} (h : j≤k) (n : ℤ) (hj : fits j n) :
    windowLetter k n=windowLetter j n := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [window_step k n (fits_mono hk hj),ih]

noncomputable def bilateralSign (n : ℤ) : Sign := windowLetter (exists_fits n).choose n

theorem bilateral_letter (j : ℕ) (n : ℤ) (h : fits j n) :
    bilateralSign n = windowLetter j n := by
  let k := (exists_fits n).choose
  have hk := (exists_fits n).choose_spec
  change windowLetter k n=_
  rcases le_total k j with hh|hh
  · exact (window_coherent hh n hk).symm
  · exact window_coherent hh n h

noncomputable def subCharge (n : ℤ) : ℤ := chargeOf (bilateralSign n)

theorem tile_split (a j : ℕ) (s : Sign) :
    tile (a+j) s=(tile a s).flatMap (tile j) := by
  induction a generalizing s with
  | zero => simp [tile]
  | succ a ih =>
    rw [Nat.succ_add]
    cases s <;> simp only [tile,List.flatMap_append,ih]

theorem window_split (a j : ℕ) :
    window (a+j)=(window a).flatMap (tile j) := by
  simp [window,tile_split,List.flatMap_append]

theorem flat_tile_getD (xs : List Sign) (j k i : ℕ) (hk : k<xs.length) (hi : i<4^j) :
    (xs.flatMap (tile j)).getD (k*4^j+i) .plus =
      (tile j (xs.getD k .plus)).getD i .plus := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.flatMap_cons,zero_mul,zero_add,List.getD_cons_zero]
      exact getD_left _ _ _ (by simpa [tile_length] using hi)
    | succ k =>
      have hk' : k<xs.length := by simpa using hk
      simp only [List.flatMap_cons,List.getD_cons_succ,Nat.succ_mul]
      rw [getD_right (tile j x) _ _ (by rw [tile_length]; omega),tile_length]
      rw [show k*4^j+4^j+i-4^j=k*4^j+i by omega]
      exact ih k hk'

theorem aligned_tile_letters (j : ℕ) (k : ℤ) :
    ∃ s : Sign, ∀ i : ℕ, i<4^j →
      bilateralSign (k*M j+i)= (tile j s).getD i .plus := by
  obtain ⟨a,ha⟩ := exists_fits k
  let b := (k+M a).toNat
  have hb0 : 0≤k+M a := by linarith [ha.1]
  have hB : (b:ℤ)=k+M a := Int.toNat_of_nonneg hb0
  have hb : b<(window a).length := by
    have h' : (b:ℤ)<(window a).length := by
      rw [hB,window_length]; push_cast; exact (add_lt_add_right ha.2 _).trans_eq (by unfold M; ring)
    exact_mod_cast h'
  refine ⟨(window a).getD b .plus,?_⟩
  intro i hi
  have hI : (i:ℤ)<M j := by unfold M; exact_mod_cast hi
  have hI0 : 0≤(i:ℤ) := by positivity
  have hP := M_pos j
  have hla : -M (a+j) ≤ k*M j+i := by
    rw [M_add,neg_mul_eq_neg_mul]
    have h := mul_le_mul_of_nonneg_right ha.1 hP.le
    linarith
  have huh : k*M j+i<M (a+j) := by
    rw [M_add]
    have hk' : k+1≤M a := by linarith only [Int.add_one_le_iff.mpr ha.2]
    have hh := mul_le_mul_of_nonneg_right hk' hP.le
    nlinarith only [hh,hI]
  rw [bilateral_letter (a+j) _ ⟨hla,huh⟩,windowLetter,window_split]
  have hnum : (k*M j+(i:ℤ)+M (a+j)).toNat=b*4^j+i := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg (by linarith : 0≤k*M j+(i:ℤ)+M (a+j)),hB,M_add]
    unfold M
    ring
  rw [hnum]
  exact flat_tile_getD _ j b i hb hi

def chargeSum (c : ℤ→ℤ) (a : ℤ) (N : ℕ) : ℤ :=
  ∑ i ∈ Finset.range N, c (a+(i:ℤ))

theorem chargeSum_add (c : ℤ→ℤ) (a : ℤ) (N K : ℕ) :
    chargeSum c a (N+K)=chargeSum c a N+chargeSum c (a+N) K := by
  unfold chargeSum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  congr 1
  ring

theorem sum_tile_index (l : List Sign) :
    (∑ i ∈ Finset.range l.length, chargeOf (l.getD i .plus)) = charge l := by
  induction l with
  | nil => simp [charge]
  | cons x xs ih =>
    simp only [List.length_cons, Finset.sum_range_succ',List.getD_cons_succ,List.getD_cons_zero,
      ih,charge,List.map_cons,List.sum_cons]
    simp only [charge] at ih
    exact add_comm _ _

theorem aligned_charge (j : ℕ) (k : ℤ) :
    |chargeSum subCharge (k*M j) (4^j)|=(2:ℤ)^j := by
  obtain ⟨s,hs⟩ := aligned_tile_letters j k
  have he : chargeSum subCharge (k*M j) (4^j) = charge (tile j s) := by
    rw [←sum_tile_index,tile_length]
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg chargeOf (hs i (Finset.mem_range.mp hi))
  rw [he,tile_charge,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤2^j)]
  cases s <;> simp [chargeOf]

theorem abs_chargeSum (c : ℤ→ℤ) (hc : ∀ n, |c n|≤1) (a : ℤ) (N : ℕ) :
    |chargeSum c a N|≤N := by
  unfold chargeSum
  exact (Finset.abs_sum_le_sum_abs ..).trans (by simpa using
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => hc (a+i)))

theorem sub_abs (n : ℤ) : |subCharge n|≤1 := by
  unfold subCharge
  cases bilateralSign n <;> decide

theorem blockBound (j : ℕ) (k : ℤ) (q : ℕ) :
    |chargeSum subCharge (k*M j) (q*4^j)|≤(q:ℤ)*2^j := by
  induction q with
  | zero => simp [chargeSum]
  | succ q ih =>
    rw [Nat.succ_mul,chargeSum_add]
    have hcast : ((q*4^j:ℕ):ℤ) = (q:ℤ)*M j := by unfold M; push_cast; rfl
    rw [hcast,←add_mul]
    exact (abs_add_le _ _).trans (by rw [aligned_charge]; push_cast; nlinarith)

theorem fixedScale (j : ℕ) (a : ℤ) (N : ℕ) :
    (M j)*|chargeSum subCharge a N| ≤ 2*(M j)^2 + (N:ℤ)*2^j := by
  let m := 4^j
  have hm : 0<m := by dsimp [m]; positivity
  have hmz : (m:ℤ)=M j := by unfold m M; push_cast; rfl
  let k := a/M j+1
  have ha : 0≤k*M j-a := by
    dsimp [k]
    rw [add_mul,one_mul]
    have h₀ := Int.emod_lt_of_pos a (M_pos j)
    have h₁ := Int.emod_add_mul_ediv a (M j)
    rw [mul_comm (M j)] at h₁
    omega
  have hb : k*M j-a≤M j := by
    dsimp [k]
    rw [add_mul,one_mul]
    have h₀ := Int.emod_nonneg a (ne_of_gt (M_pos j))
    have h₁ := Int.emod_add_mul_ediv a (M j)
    rw [mul_comm (M j)] at h₁
    omega
  let p := (k*M j-a).toNat
  have hpz : (p:ℤ)=k*M j-a := Int.toNat_of_nonneg ha
  have hp : p≤m := by exact_mod_cast (show (p:ℤ)≤(m:ℤ) by rw [hpz,hmz]; exact hb)
  by_cases hPN : p≤N
  · let q := (N-p)/m
    let r := (N-p)%m
    have hr : r<m := Nat.mod_lt _ hm
    have hsplit : N=p+q*m+r := by
      have hh := Nat.mod_add_div (N-p) m
      dsimp [q,r]
      rw [Nat.mul_comm ((N-p)/m)] 
      omega
    have hpre : a+(p:ℤ)=k*M j := by rw [hpz]; ring
    have ha1 := abs_chargeSum subCharge sub_abs a p
    have ha2 : |chargeSum subCharge (a+p) (q*m)|≤(q:ℤ)*2^j := by
      rw [hpre]; exact blockBound j k q
    have ha3 := abs_chargeSum subCharge sub_abs (a+(p+q*m:ℕ)) r
    have hsum : |chargeSum subCharge a N|≤2*M j+(q:ℤ)*2^j := by
      rw [hsplit,chargeSum_add,chargeSum_add]
      refine (abs_add_le _ _).trans ?_
      have hp' : (p:ℤ)≤M j := by exact hpz ▸ hb
      have hr' : (r:ℤ)≤M j := by rw [←hmz]; exact_mod_cast hr.le
      linarith [abs_add_le (chargeSum subCharge a p) (chargeSum subCharge (a+p) (q*m))]
    have hq : (q:ℤ)*M j≤(N:ℤ) := by
      rw [←hmz,←Int.natCast_mul]
      exact_mod_cast (show q*m≤N by omega)
    have h1 := mul_le_mul_of_nonneg_left hsum (M_pos j).le
    have h2 := mul_le_mul_of_nonneg_right hq (show (0:ℤ)≤2^j by positivity)
    nlinarith only [h1,h2]
  · have hn : (N:ℤ)≤M j := by rw [←hmz]; exact_mod_cast ((Nat.le_of_lt (Nat.lt_of_not_ge hPN)).trans hp)
    have h1 := mul_le_mul_of_nonneg_left ((abs_chargeSum subCharge sub_abs a N).trans hn) (M_pos j).le
    have h2 : (0:ℤ)≤(N:ℤ)*2^j := by positivity
    nlinarith only [h1,h2, sq_nonneg (M j)]

def uniformMeanZero (c : ℤ→ℤ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ a : ℤ, ∀ N : ℕ, N₀≤N →
    (|chargeSum c a N|:ℝ) ≤ ε*(N:ℝ)

theorem substitution_uniform_mean : uniformMeanZero subCharge := by
  intro ε hε
  have hsmall : ∃ j : ℕ, (1/2:ℝ)^j < ε/2 := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num)
      (show (1/2:ℝ)<1 by norm_num)
    exact (ht.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/2))).exists
  obtain ⟨j,hj⟩ := hsmall
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (4*(M j:ℝ)/ε)
  refine ⟨N₀,?_⟩
  intro a N hN
  have hM : (0:ℝ)<(M j:ℝ) := by exact_mod_cast M_pos j
  have hN' : (4*(M j:ℝ)/ε) < (N:ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hA : 2*(M j:ℝ) ≤ (ε/2)*(N:ℝ) := by
    have hh := (div_lt_iff₀ hε).mp hN'
    linarith
  have hratio : (2:ℝ)^j/(M j:ℝ)=(1/2:ℝ)^j := by
    unfold M
    push_cast
    rw [←div_pow]
    norm_num
  have hB : (2:ℝ)^j ≤ (ε/2)*(M j:ℝ) :=
    (div_le_iff₀ hM).mp (hratio ▸ hj.le)
  have hraw := fixedScale j a N
  have hraw' : (M j:ℝ)*(|chargeSum subCharge a N|:ℝ) ≤
      2*(M j:ℝ)^2+(N:ℝ)*2^j := by exact_mod_cast hraw
  have hC := mul_le_mul_of_nonneg_right hA hM.le
  have hD := mul_le_mul_of_nonneg_left hB (show (0:ℝ)≤N by positivity)
  apply le_of_mul_le_mul_left _ hM
  nlinarith only [hraw',hC,hD]

def hp (c : ℤ→ℤ) : ℕ→ℤ
  | 0 => 0
  | n+1 => hp c n + c n

def hn (c : ℤ→ℤ) : ℕ→ℤ
  | 0 => 0
  | n+1 => hn c n - c (-((n:ℤ)+1))

def H (c : ℤ→ℤ) : ℤ→ℤ
  | .ofNat n => hp c n
  | .negSucc n => hn c (n+1)

theorem H_step (c : ℤ→ℤ) (x : ℤ) : H c (x+1)=H c x+c x := by
  cases x with
  | ofNat n =>
    rw [show (Int.ofNat n)+1=Int.ofNat (n+1) by exact (Int.natCast_succ n).symm]
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      rw [show (Int.negSucc 0)+1=0 by decide]
      simp [H, hn,hp,Int.negSucc_eq]
    | succ n =>
      rw [show (Int.negSucc (n+1))+1=Int.negSucc n by omega]
      change hn c (n+1)=hn c (n+1+1)+c (Int.negSucc (n+1))
      rw [show hn c (n+1+1)=hn c (n+1)-c (-((↑(n+1):ℤ)+1)) by rfl,show Int.negSucc (n+1)=-((↑(n+1):ℤ)+1) by omega]
      ring

def height (c : ℤ→ℤ) (a : ℤ) : ℤ := H c (a+1)

theorem H_diff (c : ℤ→ℤ) (a : ℤ) (N : ℕ) :
    H c (a+N)-H c a=chargeSum c a N := by
  induction N with
  | zero => simp [chargeSum]
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc,H_step,chargeSum,Finset.sum_range_succ,←chargeSum,←ih]
    ring

theorem height_diff (c : ℤ→ℤ) (a : ℤ) (N : ℕ) :
    height c (a+N)-height c a=chargeSum c (a+1) N := by
  unfold height
  rw [show a+(N:ℤ)+1=a+1+N by ring,H_diff]

def deletionOK (c : ℤ→ℤ) (S : Set ℤ) (C : ℤ) : Prop :=
  ∀ a b : ℤ, a≤b → (∀ n ∈ Icc a b, n∉S) → |height c b-height c a|≤C

noncomputable def indicator (S : Set ℤ) (n : ℤ) : ℤ := by
  classical
  exact if n∈S then 1 else 0

theorem indicator_nonneg (S : Set ℤ) (n : ℤ) : 0 ≤ indicator S n := by
  classical
  unfold indicator
  split <;> norm_num

theorem indicator_hit (S : Set ℤ) (a : ℤ) (N : ℕ)
    (h : ∃ x : ℤ, a≤x ∧ x<a+N ∧ x∈S) : 1≤chargeSum (indicator S) a N := by
  classical
  obtain ⟨x,h₁,h₂,hx⟩ := h
  have hx' : (((x-a).toNat:ℕ):ℤ)=x-a := Int.toNat_of_nonneg (by omega)
  have hi : (x-a).toNat ∈ Finset.range N := by
    rw [Finset.mem_range]
    omega
  have hle := Finset.single_le_sum (f := fun i : ℕ => indicator S (a+i))
      (fun i (_ : i ∈ Finset.range N) => indicator_nonneg S (a+i)) hi
  dsimp only at hle
  rwa [show a+((x-a).toNat:ℤ)=x by omega, indicator,if_pos hx] at hle

theorem every_substitution_block_hit (S : Set ℤ) (C : ℤ) (hS : deletionOK subCharge S C)
    (j : ℕ) (hj : C<(2:ℤ)^j) (a : ℤ) :
    ∃ x : ℤ, a≤x ∧ x<a+(3*(4:ℕ)^j:ℕ) ∧ x∈S := by
  classical
  obtain ⟨k,hk₁,hk₂⟩ := aligned_predecessor a (M j) (M_pos j)
  have hm : ((4^j:ℕ):ℤ)=M j := by unfold M; push_cast; rfl
  by_contra! h
  have hh := hS (k*M j-1) (k*M j+M j-1) (by linarith [M_pos j]) ?_
  · have ht := height_diff subCharge (k*M j-1) (4^j)
    rw [hm,show k*M j-1+M j=k*M j+M j-1 by ring,sub_add_cancel] at ht
    rw [ht,aligned_charge] at hh
    omega
  · intro n hn
    apply h n (hk₁.trans hn.1)
    push_cast
    change n<a+3*M j
    exact hn.2.trans_lt hk₂

theorem twoPow_ge (j : ℕ) : (j:ℤ)+1≤2^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ]; push_cast; linarith

theorem substitution_no_zero_density_deletion (S : Set ℤ) (hS : uniformMeanZero (indicator S)) :
    ∀ C : ℤ, ¬deletionOK subCharge S C := by
  intro C hC
  let j := C.toNat
  have hj : C<(2:ℤ)^j := by have hh := twoPow_ge j; dsimp [j] at *; omega
  let m := 3*(4:ℕ)^j
  have hm : 0<m := by dsimp [m]; positivity
  have hblock (a : ℤ) : 1≤chargeSum (indicator S) a m :=
    indicator_hit S a m (every_substitution_block_hit S C hC j hj a)
  have hb (q : ℕ) : (q:ℤ)≤chargeSum (indicator S) 0 (q*m) := by
    induction q with
    | zero => simp [chargeSum]
    | succ q ih =>
      rw [Nat.succ_mul,chargeSum_add]
      push_cast
      linarith only [ih,hblock (0+((q:ℤ)*(m:ℤ)))]
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  obtain ⟨N₀,hN₀⟩ := hS (1/(2*(m:ℝ))) (by positivity)
  let q := N₀+1
  have hq : 0<q := by dsimp [q]; omega
  have hz : N₀≤q*m := by
    have h₁ : q≤q*m := by
      have := Nat.mul_le_mul_left q (show 1≤m by omega)
      simpa using this
    dsimp [q] at *
    omega
  have hh := hN₀ 0 (q*m) hz
  have hh' : (q:ℝ) ≤ (|chargeSum (indicator S) 0 (q*m)|:ℝ) := by
    exact_mod_cast ((hb q).trans (le_abs_self _))
  have he : (1/(2*(m:ℝ)))*((q*m:ℕ):ℝ)=(q:ℝ)/2 := by
    push_cast
    field_simp
  rw [he] at hh
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  linarith

def sparseSet : Set ℤ := {n | ∃ j : ℕ, 1≤j ∧ n=(2:ℤ)^j}
noncomputable def sparseCharge := indicator sparseSet

theorem sparse_sep (j : ℕ) {x y : ℤ} (hx : x∈sparseSet) (hy : y∈sparseSet)
    (hJ : (2:ℤ)^j≤x) (hxy : x<y) : x+(2:ℤ)^j≤y := by
  obtain ⟨i,_,rfl⟩ := hx
  obtain ⟨k,_,rfl⟩ := hy
  have hik : i<k := by
    by_contra! h
    exact (not_le_of_gt hxy) (pow_le_pow_right₀ (by decide) h)
  have h := pow_le_pow_right₀ (a := (2:ℤ)) (by decide) (Nat.succ_le_of_lt hik)
  rw [pow_succ] at h
  linarith

theorem count_range (S : Set ℤ) (a : ℤ) (N : ℕ) [DecidablePred fun i : ℕ => a+(i:ℤ)∈S] :
    chargeSum (indicator S) a N = ((Finset.range N).filter fun i : ℕ => a+(i:ℤ)∈S).card := by
  classical
  rw [chargeSum,Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : a+(i:ℤ)∈S <;> simp [indicator,h]

theorem sparse_early_bound (j : ℕ) (a : ℤ) (N : ℕ) :
    chargeSum (indicator (sparseSet ∩ Iio ((2:ℤ)^j))) a N ≤ (2:ℤ)^j := by
  classical
  let S := sparseSet ∩ Iio ((2:ℤ)^j)
  change chargeSum (indicator S) a N ≤ _
  rw [count_range]
  let A := (Finset.range N).filter fun i : ℕ => a+(i:ℤ)∈S
  have hmul : ((2^j:ℕ):ℤ)=(2:ℤ)^j := by push_cast; rfl
  have hcard : A.card≤(Finset.range (2^j)).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => (a+(i:ℤ)).toNat)
    · intro i hi
      have hA := (Finset.mem_filter.1 hi).2
      have hx : 0≤a+(i:ℤ) := by
        obtain ⟨k,_,hk⟩ := hA.1
        rw [hk]; positivity
      have hy : a+(i:ℤ)<(2:ℤ)^j := hA.2
      change (a+(i:ℤ)).toNat ∈ Finset.range (2^j)
      rw [Finset.mem_range]
      have hcast := Int.toNat_of_nonneg hx
      omega
    · intro i hi k hk hik
      have hpos (t : ℕ) (ht : t∈A) : 0≤a+(t:ℤ) := by
        obtain ⟨l,_,hl⟩ := (Finset.mem_filter.1 ht).2.1
        rw [hl]; positivity
      change (a+(i:ℤ)).toNat=(a+(k:ℤ)).toNat at hik
      have h1 := Int.toNat_of_nonneg (hpos i hi)
      have h2 := Int.toNat_of_nonneg (hpos k hk)
      omega
  rw [Finset.card_range] at hcard
  exact (Int.ofNat_le.mpr hcard).trans_eq hmul

theorem sparse_late_block (j : ℕ) (a : ℤ) (N : ℕ) (hN : N≤2^j) :
    chargeSum (indicator (sparseSet ∩ Ici ((2:ℤ)^j))) a N ≤ 1 := by
  classical
  let S := sparseSet ∩ Ici ((2:ℤ)^j)
  change chargeSum (indicator S) a N≤_
  rw [count_range]
  let A := (Finset.range N).filter fun i : ℕ => a+(i:ℤ)∈S
  have hmul : ((2^j:ℕ):ℤ)=(2:ℤ)^j := by push_cast; rfl
  have haux (i k : ℕ) (hi : i∈A) (hk : k∈A) : ¬i<k := by
    have hI := Finset.mem_filter.1 hi
    have hK := Finset.mem_filter.1 hk
    have hIR := Finset.mem_range.1 hI.1
    have hKR := Finset.mem_range.1 hK.1
    intro hik
    have hsep := sparse_sep j hI.2.1 hK.2.1 hI.2.2 (by omega)
    omega
  have hh : A.card≤1 := Finset.card_le_one.2 (by
    intro i hi k hk
    exact le_antisymm (not_lt.1 (haux k i hk hi)) (not_lt.1 (haux i k hi hk)))
  exact_mod_cast hh

theorem sparse_late_bound (j : ℕ) (a : ℤ) (N : ℕ) :
    chargeSum (indicator (sparseSet ∩ Ici ((2:ℤ)^j))) a N ≤ (N/(2^j:ℕ):ℕ)+1 := by
  let S := sparseSet ∩ Ici ((2:ℤ)^j)
  let m := (2:ℕ)^j
  have hm : 0<m := by dsimp [m]; positivity
  have hblock (b : ℤ) (q : ℕ) : chargeSum (indicator S) b (q*m)≤q := by
    induction q with
    | zero => simp [chargeSum]
    | succ q ih =>
      rw [Nat.succ_mul,chargeSum_add]
      push_cast
      linarith only [ih,sparse_late_block j (b+(q:ℤ)*(m:ℤ)) m (by rfl)]
  have hN : N=(N/m)*m+N%m := by rw [Nat.mul_comm,add_comm,Nat.mod_add_div]
  change chargeSum (indicator S) a N ≤ ((N/m:ℕ):ℤ)+1
  conv_lhs => rw [hN,chargeSum_add]
  linarith only [hblock a (N/m), sparse_late_block j (a+(((N/m)*m:ℕ):ℤ)) (N%m) (Nat.le_of_lt (Nat.mod_lt _ hm))]

theorem sparse_partition (j : ℕ) (a : ℤ) (N : ℕ) :
    chargeSum sparseCharge a N =
      chargeSum (indicator (sparseSet ∩ Iio ((2:ℤ)^j))) a N +
      chargeSum (indicator (sparseSet ∩ Ici ((2:ℤ)^j))) a N := by
  classical
  unfold sparseCharge chargeSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : a+(i:ℤ)∈sparseSet <;>
  by_cases h' : a+(i:ℤ)<(2:ℤ)^j
  · simp [indicator,h,h',not_le.2 h']
  · simp [indicator,h,h',not_lt.1 h']
  · simp [indicator,h]
  · simp [indicator,h]

theorem sparse_uniform_mean : uniformMeanZero sparseCharge := by
  intro ε hε
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num)).eventually
      (gt_mem_nhds (by linarith : (0:ℝ)<ε/2))).exists
  let m := (2:ℕ)^j
  have hm : 0<m := by dsimp [m]; positivity
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hmz : (m:ℤ)=(2:ℤ)^j := by unfold m; push_cast; rfl
  have he : (1:ℝ)/m=(1/2:ℝ)^j := by
    dsimp [m]; push_cast; rw [div_pow,one_pow]
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (2*((m:ℝ)+1)/ε)
  refine ⟨N₀,?_⟩
  intro a N hN
  have hquot : (N/m:ℕ)*m≤N := Nat.div_mul_le_self _ _
  have hquot' : ((N/m:ℕ):ℝ)*(m:ℝ)≤N := by exact_mod_cast hquot
  have hbound : ((N/m:ℕ):ℝ)≤(N:ℝ)/(m:ℝ) := (le_div_iff₀ hm').2 hquot'
  have hr : (N:ℝ)/(m:ℝ) ≤ (ε/2)*(N:ℝ) := by
    rw [div_eq_mul_inv,←one_div,he,mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_right hj.le (by positivity)
  have hl : (m:ℝ)+1 ≤ (ε/2)*(N:ℝ) := by
    have hN' : 2*((m:ℝ)+1)/ε<(N:ℝ) := hN₀.trans_le (by exact_mod_cast hN)
    linarith only [(div_lt_iff₀ hε).1 hN']
  have hraw : chargeSum sparseCharge a N≤(m:ℤ)+((N/m:ℕ):ℤ)+1 := by
    rw [sparse_partition j a N]
    have hA := sparse_early_bound j a N
    have hB := sparse_late_bound j a N
    change chargeSum (indicator (sparseSet ∩ Ici ((2:ℤ)^j))) a N ≤ ((N/m:ℕ):ℤ)+1 at hB
    linarith only [hA,hB,hmz]
  have hnonneg : 0≤chargeSum sparseCharge a N := by
    apply Finset.sum_nonneg
    intro i hi
    exact indicator_nonneg sparseSet (a+i)
  rw [abs_of_nonneg (show (0:ℝ)≤(chargeSum sparseCharge a N:ℝ) by exact_mod_cast hnonneg)]
  have hraw' : (chargeSum sparseCharge a N:ℝ)≤(m:ℝ)+((N/m:ℕ):ℝ)+1 := by
    have hh := Int.cast_le (R := ℝ).2 hraw
    push_cast at hh
    exact hh
  linarith only [hraw',hbound,hr,hl]

theorem sparse_deletion_preserves_constant : deletionOK sparseCharge sparseSet 0 := by
  classical
  intro a b hab hfree
  let N := (b-a).toNat
  have hN : (N:ℤ)=b-a := Int.toNat_of_nonneg (by omega)
  rw [show b=a+(N:ℤ) by omega,height_diff]
  have hzero : chargeSum sparseCharge (a+1) N = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [sparseCharge,indicator,
      hfree (a+1+i) (show a+1+(i:ℤ)∈Icc a b from ⟨by omega,by omega⟩)]
  rw [hzero,abs_zero]

theorem sparse_unbounded_height : ∀ C : ℤ, ∃ n : ℤ, C<height sparseCharge n := by
  classical
  intro C
  let q := C.toNat+1
  let N := (2:ℕ)^q+1
  have hN : (N:ℤ)=(2:ℤ)^q+1 := by dsimp [N]; push_cast; rfl
  let A := (Finset.range N).filter fun i : ℕ => (0:ℤ)+(i:ℤ)∈sparseSet
  have hb : (Finset.range q).card≤A.card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => (2:ℕ)^(i+1))
    · intro i hi
      have hI := Finset.mem_range.1 hi
      have hs : i+1≤q := by omega
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_,⟨i+1,by omega,?_⟩⟩
      · exact Nat.lt_succ_of_le (pow_le_pow_right₀ (by decide) hs)
      · push_cast; simp
    · intro i hi k hk he
      change (2:ℕ)^(i+1)=2^(k+1) at he
      have he' := (pow_right_injective₀ (show 0<(2:ℕ) by decide) (show (2:ℕ)≠1 by decide)) he
      omega
  refine ⟨(N:ℤ)-1,?_⟩
  have hh := H_diff sparseCharge 0 N
  simp [H,hp] at hh
  change C<H sparseCharge ((N:ℤ)-1+1)
  rw [sub_add_cancel]
  change C<hp sparseCharge N
  rw [hh]
  unfold sparseCharge
  rw [count_range]
  have hq : (q:ℤ)≤(A.card:ℤ) := by exact_mod_cast (show q≤A.card by simpa using hb)
  change C<(A.card:ℤ)
  dsimp [q] at hq
  omega

theorem section82_two_stack_diagnostic :
    uniformMeanZero sparseCharge ∧ uniformMeanZero subCharge ∧
    (∀ C : ℤ, ∃ n : ℤ, C<height sparseCharge n) ∧
    deletionOK sparseCharge sparseSet 0 ∧
    (∀ S : Set ℤ, uniformMeanZero (indicator S) → ∀ C : ℤ, ¬ deletionOK subCharge S C) :=
  ⟨sparse_uniform_mean,substitution_uniform_mean,sparse_unbounded_height,
    sparse_deletion_preserves_constant,substitution_no_zero_density_deletion⟩

end WannierStackDiagnostics
