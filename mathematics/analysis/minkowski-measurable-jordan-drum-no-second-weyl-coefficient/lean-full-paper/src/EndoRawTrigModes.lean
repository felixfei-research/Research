import EndoCosineComplete
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000

def endoRawTrig (a : ℝ) (s : Bool) (n : ℤ) (x : ℝ) : ℝ :=
  if s then Real.sin (endoFrequency a n*x) else Real.cos (endoFrequency a n*x)

theorem endo_rawTrig_cont (a : ℝ) (s : Bool) (n : ℤ) : Continuous (endoRawTrig a s n) := by
  cases s
  · change Continuous (fun x => Real.cos (endoFrequency a n*x)); fun_prop
  · change Continuous (fun x => Real.sin (endoFrequency a n*x)); fun_prop

theorem endo_rawTrig_scaled {a : ℝ} (ha : 0<a) (s : Bool) (n : ℤ) :
    ∃ c : ℝ, ∃ k : ℕ, endoRawTrig a s n = c • endoTrig a s k := by
  cases s
  · refine ⟨endoCosNorm a n.natAbs,n.natAbs,?_⟩
    funext x
    change Real.cos (endoFrequency a n*x) = (endoCosNorm a n.natAbs) *
      ((endoCosNorm a n.natAbs)⁻¹*Real.cos (endoFrequency a n.natAbs*x))
    rw [endo_cos_int_abs,←mul_assoc, mul_inv_cancel₀ (endo_cosNorm_pos ha _).ne',one_mul]
  · cases n with
    | ofNat n =>
      cases n with
      | zero =>
        refine ⟨0,0,?_⟩
        funext x
        simp [endoRawTrig,endoFrequency]
      | succ n =>
        refine ⟨endoSinNorm a,n,?_⟩
        funext x
        change Real.sin (endoFrequency a (Int.ofNat (n+1))*x) =
          endoSinNorm a*((endoSinNorm a)⁻¹*Real.sin (endoFrequency a (Int.ofNat (n+1))*x))
        rw [←mul_assoc,mul_inv_cancel₀ (endo_sinNorm_pos ha).ne',one_mul]
    | negSucc n =>
      refine ⟨-endoSinNorm a,n,?_⟩
      funext x
      change Real.sin (endoFrequency a (Int.negSucc n)*x) =
        -endoSinNorm a*((endoSinNorm a)⁻¹*Real.sin (endoFrequency a (Int.ofNat (n+1))*x))
      rw [show endoFrequency a (Int.negSucc n)*x = -(endoFrequency a (Int.ofNat (n+1))*x) by
        simp [endoFrequency,Int.cast_negSucc]; ring,Real.sin_neg,←mul_assoc,neg_mul,
        mul_inv_cancel₀ (endo_sinNorm_pos ha).ne',neg_one_mul]

def endoRawRectMode (a b : ℝ) (s t : Bool) (k : ℤ×ℤ) (z : ℝ×ℝ) : ℝ :=
  endoRawTrig a s k.1 z.1 * endoRawTrig b t k.2 z.2
theorem endo_rawRectMode_cont (a b : ℝ) (s t : Bool) (k : ℤ×ℤ) :
    Continuous (endoRawRectMode a b s t k) :=
  ((endo_rawTrig_cont a s k.1).comp continuous_fst).mul ((endo_rawTrig_cont b t k.2).comp continuous_snd)

theorem endo_rawRectMode_scaled {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (k : ℤ×ℤ) :
    ∃ c : ℝ, ∃ j : ℕ×ℕ, endoRawRectMode a b s t k = c • endoRectMode a b s t j := by
  obtain ⟨c,m,H⟩ := endo_rawTrig_scaled ha s k.1
  obtain ⟨d,n,J⟩ := endo_rawTrig_scaled hb t k.2
  refine ⟨c*d,(m,n),?_⟩
  funext z
  simp only [endoRawRectMode,endoRectMode,H,J,Pi.smul_apply,smul_eq_mul]
  ring

theorem endo_rawMode_orthog {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (u : EndoRectL2 a b)
    (H : ∀ k, ⟪endoModeLp a b s t k,u⟫_ℝ=0) (k : ℤ×ℤ) :
    endoRectPair (endoRawRectMode a b s t k) (endo_rawRectMode_cont a b s t k) u = 0 := by
  obtain ⟨c,j,hj⟩ := endo_rawRectMode_scaled ha hb s t k
  have HE : (endo_rect_cont_memLp (endo_rawRectMode_cont a b s t k)).toLp
       (endoRawRectMode a b s t k) = c • endoModeLp a b s t j := by
    unfold endoModeLp
    rw [←MemLp.toLp_const_smul]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ (congrFun hj)
  change ⟪_,u⟫_ℝ=0
  rw [HE,real_inner_smul_left,H,mul_zero]
#print axioms endo_rawTrig_scaled
#print axioms endo_rawMode_orthog
end EndoConnected
