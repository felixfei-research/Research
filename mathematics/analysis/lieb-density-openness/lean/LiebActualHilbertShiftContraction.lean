import LiebActualHilbertUnilateralShift

/-! Continuous two-segment path through the punctured Hilbert
space, exactly the unilateral-shift contraction in Corollary 2.
The first segment uses absence of nonpositive eigenvalues;
the second uses the missing first-chain coordinate. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {ι : Type*}
local notation "L" => lp (fun _ : ι=>ℝ) 2
local notation "I" => Set.Icc (0:ℝ) 1

def actualLpShiftBase (e:ℕ↪ι) : L := by
  classical
  exact lp.single 2 (e 0) 1

theorem actual_lp_shift_base_first (e:ℕ↪ι) : actualLpShiftBase e (e 0)=1 := by
  classical
  simp [actualLpShiftBase,lp.single_apply]

def actualLpShiftPath (e:ℕ↪ι) (v:L) (t:I) : L :=
  (1-min (2*(t:ℝ)) 1) • v + (min (2*(t:ℝ)) 1) •
    ((1-max (2*(t:ℝ)-1) 0) • actualLpChainShift e v + max (2*(t:ℝ)-1) 0 • actualLpShiftBase e)

theorem actual_lp_first_segment_nonzero (e:ℕ↪ι) (v:L) (hv:v≠0) (a:ℝ) (ha:0≤a) (ha1:a≤1) :
    (1-a) • v+a • actualLpChainShift e v≠0 := by
  intro h
  by_cases h0:a=0
  · simp [h0] at h
    exact hv h
  have hpos:0<a:=lt_of_le_of_ne ha (Ne.symm h0)
  have he:a • actualLpChainShift e v= (-(1-a)) • v := by
    calc
      _ = -((1-a) • v) := eq_neg_of_add_eq_zero_right h
      _ = _ := (neg_smul _ _).symm
  have hh:actualLpChainShift e v= (-(1-a)/a) • v := by
    calc
      _ = a⁻¹ • (a • actualLpChainShift e v) := by rw [smul_smul,inv_mul_cancel₀ h0,one_smul]
      _ = _ := by rw [he,smul_smul,div_eq_mul_inv,mul_comm]
  exact hv (actual_lp_chain_shift_nonpositive_eigen e v _ (div_nonpos_of_nonpos_of_nonneg (by linarith) ha) hh)

theorem actual_lp_second_segment_nonzero (e:ℕ↪ι) (v:L) (hv:v≠0) (b:ℝ) (hb:0≤b) :
    (1-b) • actualLpChainShift e v+b • actualLpShiftBase e≠0 := by
  intro h
  by_cases h0:b=0
  · have hh:actualLpChainShift e v=actualLpChainShift e 0 := by simpa [h0] using h
    exact hv ((actualLpChainShift e).injective hh)
  have hE:=congrArg (fun w:L=>w (e 0)) h
  simp only [lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
    actual_lp_chain_shift_first,actual_lp_shift_base_first,smul_zero,smul_eq_mul,mul_one,zero_add] at hE
  change (1-b)*0+b=0 at hE
  exact h0 (by linarith only [hE])

theorem actual_lp_shift_path_nonzero (e:ℕ↪ι) (v:L) (hv:v≠0) (t:I) : actualLpShiftPath e v t≠0 := by
  unfold actualLpShiftPath
  by_cases h:(t:ℝ)≤1/2
  · have h1:2*(t:ℝ)≤1:=by linarith
    rw [min_eq_left h1,max_eq_right (by linarith : 2*(t:ℝ)-1≤0),sub_zero,one_smul,zero_smul,add_zero]
    exact actual_lp_first_segment_nonzero e v hv _ (mul_nonneg (by norm_num) t.2.1) h1
  · have h1:1≤2*(t:ℝ):=by linarith
    rw [min_eq_right h1,max_eq_left (by linarith : 0≤2*(t:ℝ)-1),sub_self,zero_smul,zero_add,one_smul]
    exact actual_lp_second_segment_nonzero e v hv _ (by linarith)

theorem actual_lp_shift_path_continuous (e:ℕ↪ι) : Continuous (fun q:L×I=>actualLpShiftPath e q.1 q.2) := by
  let a (q:L×I):ℝ:=min (2*(q.2:ℝ)) 1
  let b (q:L×I):ℝ:=max (2*(q.2:ℝ)-1) 0
  have ht:Continuous (fun q:L×I=>(q.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  have ha:Continuous a := (continuous_const.mul ht).min continuous_const
  have hb:Continuous b := ((continuous_const.mul ht).sub continuous_const).max continuous_const
  exact ((continuous_const.sub ha).smul continuous_fst).add
    (ha.smul (((continuous_const.sub hb).smul ((actualLpChainShift e).continuous.comp continuous_fst)).add
      (hb.smul continuous_const)))

theorem actual_lp_shift_path_initial (e:ℕ↪ι) (v:L) : actualLpShiftPath e v ⟨0,by norm_num⟩=v := by
  unfold actualLpShiftPath
  norm_num

theorem actual_lp_shift_path_final (e:ℕ↪ι) (v:L) : actualLpShiftPath e v ⟨1,by norm_num⟩=actualLpShiftBase e := by
  unfold actualLpShiftPath
  norm_num

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def actualHilbertShiftPath (b:HilbertBasis ι ℝ H) (e:ℕ↪ι) (v:H) (t:I) : H :=
  b.repr.symm (actualLpShiftPath e (b.repr v) t)

theorem actual_Hilbert_shift_path_nonzero (b:HilbertBasis ι ℝ H) (e:ℕ↪ι) (v:H) (hv:v≠0) (t:I) :
    actualHilbertShiftPath b e v t≠0 := by
  intro h
  have hV:b.repr v≠0 := by
    intro h0
    apply hv
    apply b.repr.injective
    rw [h0,map_zero]
  apply actual_lp_shift_path_nonzero e (b.repr v) hV t
  apply b.repr.symm.injective
  rw [map_zero]
  exact h

theorem actual_Hilbert_shift_path_continuous (b:HilbertBasis ι ℝ H) (e:ℕ↪ι) :
    Continuous (fun q:H×I=>actualHilbertShiftPath b e q.1 q.2) :=
  b.repr.symm.continuous.comp ((actual_lp_shift_path_continuous e).comp
    ((b.repr.continuous.comp continuous_fst).prodMk continuous_snd))

theorem actual_Hilbert_shift_path_initial (b:HilbertBasis ι ℝ H) (e:ℕ↪ι) (v:H) :
    actualHilbertShiftPath b e v ⟨0,by norm_num⟩=v := by
  rw [actualHilbertShiftPath,actual_lp_shift_path_initial,LinearIsometryEquiv.symm_apply_apply]

theorem actual_Hilbert_shift_path_final (b:HilbertBasis ι ℝ H) (e:ℕ↪ι) (v:H) :
    actualHilbertShiftPath b e v ⟨1,by norm_num⟩=b.repr.symm (actualLpShiftBase e) := by
  rw [actualHilbertShiftPath,actual_lp_shift_path_final]

#print axioms actual_lp_shift_base_first
#print axioms actual_lp_first_segment_nonzero
#print axioms actual_lp_second_segment_nonzero
#print axioms actual_lp_shift_path_nonzero
#print axioms actual_lp_shift_path_continuous
#print axioms actual_lp_shift_path_initial
#print axioms actual_lp_shift_path_final
#print axioms actual_Hilbert_shift_path_nonzero
#print axioms actual_Hilbert_shift_path_continuous
#print axioms actual_Hilbert_shift_path_initial
#print axioms actual_Hilbert_shift_path_final
end LiebFiniteSpinSewing
