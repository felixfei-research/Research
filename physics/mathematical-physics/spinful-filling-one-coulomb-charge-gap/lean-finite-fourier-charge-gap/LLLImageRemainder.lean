import LLLPeriodized

namespace LLLCharge
noncomputable section

def imageGridBound (c : ℝ) := Real.exp c * ∑' k : ℤ, Real.exp (-(c/4)*(k.natAbs : ℝ))

theorem alias_explicit_grid_bound {c L x : ℝ} (hc : 0<c) (hL : 1≤L) (hx : |x|≤L/2) :
    Summable (gridTerm c L x) ∧ (∑' k, gridTerm c L x k) ≤ imageGridBound c := by
  obtain ⟨C,H⟩ := alias_uniform_sum hc
  have hs := (H L x hL hx).1
  have hm := (alias_majorant_summable hc).mul_left (Real.exp c)
  refine ⟨hs, ?_⟩
  unfold imageGridBound
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum (alias_term_bound hc hL hx) hm

/-- Actual periodized Hermite sample minus its principal-grid value,
uniform in every centered coordinate. At J=O(log M) the exponential
factor is exp(-Ω(M/log M)). -/
theorem periodized_image_remainder {L x : ℝ} (hL : 1≤L) (hx : |x|≤L/2)
    {a : ℝ} (ha : 0≤a) (n : ℕ) :
    |periodize L a n x - Real.sqrt a * oscillator n x| ≤
      Real.sqrt a*oscEnvelopeConstant n *
        Real.exp (-oscEnvelopeRate n*L^2/8)*imageGridBound (oscEnvelopeRate n/2) := by
  rw [periodized_sample_eq_principal_plus_images hL hx,mul_add,add_sub_cancel_left,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  let I := {k : ℤ // k ∉ ({0} : Finset ℤ)}
  have Hs : Summable (fun k : I => |oscillator n (x+(k.val:ℝ)*L)|) :=
    (periodized_samples_absolutely_summable hL hx n).subtype _
  have hr : 0<oscEnvelopeRate n/2 := by unfold oscEnvelopeRate; positivity
  obtain ⟨Hg,Hb⟩ := alias_explicit_grid_bound hr hL hx
  let C := oscEnvelopeConstant n*Real.exp (-oscEnvelopeRate n*L^2/8)
  have hC : 0≤C := by unfold C oscEnvelopeConstant; positivity
  have HSg : Summable (fun k : I => gridTerm (oscEnvelopeRate n/2) L x k.val) := Hg.subtype _
  have HS := HSg.mul_left C
  have Hdom (k : I) : |oscillator n (x+(k.val:ℝ)*L)| ≤ C*
      gridTerm (oscEnvelopeRate n/2) L x k.val := by
    apply one_image_exponential hL hx n
    simpa only [Finset.mem_singleton] using k.property
  have HSle := Hs.tsum_le_tsum Hdom HS
  rw [tsum_mul_left] at HSle
  have Hsub : (∑' k : I, gridTerm (oscEnvelopeRate n/2) L x k.val) ≤ imageGridBound (oscEnvelopeRate n/2) := by
    exact (Summable.tsum_subtype_le (gridTerm (oscEnvelopeRate n/2) L x)
      {k : ℤ | k ∉ ({0} : Finset ℤ)} (fun _ => (Real.exp_pos _).le) Hg).trans Hb
  have Habs : |∑' k : I, oscillator n (x+(k.val:ℝ)*L)| ≤
      ∑' k : I, |oscillator n (x+(k.val:ℝ)*L)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (show Summable fun k : I => ‖oscillator n (x+(k.val:ℝ)*L)‖ by simpa [Real.norm_eq_abs] using Hs)
  have J := mul_le_mul_of_nonneg_left (Habs.trans (HSle.trans
    (mul_le_mul_of_nonneg_left Hsub hC))) (Real.sqrt_nonneg a)
  simpa [C,mul_assoc] using J

#print axioms periodized_image_remainder
end
end LLLCharge
