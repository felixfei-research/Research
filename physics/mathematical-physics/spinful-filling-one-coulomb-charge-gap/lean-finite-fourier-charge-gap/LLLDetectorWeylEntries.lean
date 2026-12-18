import LLLDetectorMidpoint
namespace LLLCharge
noncomputable section

def integerDisplacement (M b : ℤ) := {q : ℤ // M ∣ q-b}

def integerDisplacementEquiv (M b : ℤ) (hM : M ≠ 0) : ℤ ≃ integerDisplacement M b :=
  Equiv.ofBijective (fun d => ⟨b+d*M, ⟨d,by ring⟩⟩) (by
    constructor
    · intro i j h
      have he : b+i*M = b+j*M := congrArg Subtype.val h
      exact mul_right_cancel₀ hM (add_left_cancel he)
    · intro q
      obtain ⟨d,hd⟩ := q.property
      refine ⟨d,Subtype.ext ?_⟩
      change b+d*M = q.val
      linarith only [hd, show d*M=M*d by ring])

set_option maxHeartbeats 1000000 in
/-- On the actual orbital grid, the row expansion is indexed by exactly
the compatible integer Weyl shifts. The complex phase uses the full
integer shift q, not its residue, and hence includes all alias signs. -/
theorem actual_detector_integer_weyl_entry {r a L : ℝ} {M : ℤ}
    (hr : 0 < r) (hr' : r < 1) (ha : 0 < a) (hL : 1 ≤ L)
    (hdual : a*L=2*Real.pi) (hM : M ≠ 0) (hgrid : (M:ℝ)*a=L)
    (u v : ℤ) (hu : |(u:ℝ)*a|≤L/2) (hv : |(v:ℝ)*a|≤L/2) :
    (∑' n, ((r^n * periodize L a n ((u:ℝ)*a) * periodize L a n ((v:ℝ)*a) : ℝ) : ℂ)) =
    (1 / (M:ℂ)) * ∑' q : integerDisplacement M (v-u), ∑' j : ℤ,
      gaussianWeylCharacteristic r ((j:ℝ)*a) ((q.val:ℝ)*a) *
        Complex.exp (Complex.I * (j:ℂ) * (a:ℂ)^2 * ((u:ℂ)+(q.val:ℂ)/2)) := by
  have hm : L/a = (M:ℝ) := (div_eq_iff ha.ne').mpr hgrid.symm
  rw [actual_detector_displacement_fourier hr hr' ha hL hdual hu hv, hm, Complex.ofReal_intCast]
  congr 1
  rw [← (integerDisplacementEquiv M (v-u) hM).tsum_eq]
  apply tsum_congr
  intro d
  apply tsum_congr
  intro j
  have hq : ((integerDisplacementEquiv M (v-u) hM d).val:ℝ) = (v:ℝ)-(u:ℝ)+(d:ℝ)*(M:ℝ) := by
    change ((v-u+d*M:ℤ):ℝ) = _
    push_cast
    rfl
  have hs : (v:ℝ)*a-(u:ℝ)*a+(d:ℝ)*L =
      (((integerDisplacementEquiv M (v-u) hM d).val:ℝ)*a) := by rw [hq, ← hgrid]; ring
  rw [hs]
  congr 2
  have hp : (((u:ℝ)*a+(v:ℝ)*a+(d:ℝ)*L)/2 : ℝ) =
        a*((u:ℝ)+((integerDisplacementEquiv M (v-u) hM d).val:ℝ)/2) := by
    rw [hq, ← hgrid]; ring
  rw [hp]
  push_cast
  ring

#print axioms actual_detector_integer_weyl_entry
end
end LLLCharge
