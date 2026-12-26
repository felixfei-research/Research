import KleinGordonActualHistoryStep

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

def WienerParity (v : Wiener) (k : ℤ) : Prop := ∀ n, n%2≠k%2→v n=0

def RayOdd (f : ℝ→Wiener) : Prop := ∀ t, WienerParity (f t) 1

theorem wienerParity_mul (u v : Wiener) (a b : ℤ) (hu : WienerParity u a) (hv : WienerParity v b) :
    WienerParity (wienerConvolution u v) (a+b) := by
  intro n hn
  rw [wienerConvolution_apply]
  suffices h : ∀ k, u k*v (n-k)=0 by simp only [h,tsum_zero]
  intro k
  by_cases hk : k%2=a%2
  · have hnk : (n-k)%2≠b%2 := by intro h;apply hn;omega
    rw [hv _ hnk,mul_zero]
  · rw [hu _ hk,zero_mul]

theorem rayConv_parity (f g : ℝ→Wiener) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g)
    (a b : ℤ) (hfp : ∀ t,WienerParity (f t) a) (hgp : ∀ t,WienerParity (g t) b) :
    ∀ x,WienerParity (rayConv f g x) (a+b) := by
  intro x n hn
  rw [rayConv_apply]
  have hi : Integrable (fun s=>wienerConvolution (f s) (g (x-s))) :=
    boundedIntegrable_convolution_exists wienerConvolutionCLM hf hg x
  change wienerCoordinate n (∫ s,wienerConvolution (f s) (g (x-s)))=0
  rw [←(wienerCoordinate n).integral_comp_comm hi]
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro s
  exact wienerParity_mul _ _ a b (hfp s) (hgp (x-s)) n hn

theorem rayFold_parity (f : ℝ→Wiener) (hf : BoundedIntegrable f) (hp : RayOdd f) (j : ℕ) :
    ∀ t,WienerParity (rayFold f j t) (j:ℤ) := by
  induction j with
  | zero =>
    intro t n hn
    rfl
  | succ j ih =>
    cases j with
    | zero => exact hp
    | succ j =>
      have h := rayConv_parity f (rayFold f (j+1)) hf (rayFold_boundedIntegrable f hf _) 1 ((j+1:ℕ):ℤ) hp ih
      have he : (1:ℤ)+((j+1:ℕ):ℤ)=((j+1+1:ℕ):ℤ) := by push_cast;ring
      simpa only [he,rayFold] using h

/-- Full nonlinear source of an odd-mode ray remains odd, using genuinely
all odd degrees and termwise coordinate evaluation of the convergent series. -/
theorem actual_rayNonlinear_odd (f : ℝ→Wiener) (hf : BoundedIntegrable f) (hfc : Causal f)
    (hp : RayOdd f) (c : ℕ→ℂ) (hodd : ∀ n, ¬Odd (n+3)→c n=0)
    (L : ℝ) (hL : 1≤L) (hb : ∀ t∈Icc 0 L, ‖f t‖≤L) (hcoef : ∀ n,‖c n‖≤L^(n+1))
    (t : ℝ) (ht : t∈Icc 0 L) : WienerParity (rayNonlinear c f t) 1 := by
  intro n hn
  change wienerCoordinate n (rayNonlinear c f t)=0
  unfold rayNonlinear
  rw [(wienerCoordinate n).map_tsum (rayNonlinear_summable f hf hfc c L hL hb hcoef t ht)]
  suffices h : ∀ j,wienerCoordinate n (c j • rayFold f (j+3) t)=0 by simp only [h,tsum_zero]
  intro j
  change (c j • rayFold f (j+3) t) n=0
  by_cases hj : Odd (j+3)
  · rw [lp.coeFn_smul,Pi.smul_apply]
    have hpar : ((j+3:ℕ):ℤ)%2=1 := by obtain ⟨k,hk⟩ := hj; omega
    rw [rayFold_parity f hf hp _ t n (by rwa [hpar]),smul_zero]
  · rw [hodd j hj,zero_smul]
    rfl

end KGActual
#print axioms KGActual.actual_rayNonlinear_odd
