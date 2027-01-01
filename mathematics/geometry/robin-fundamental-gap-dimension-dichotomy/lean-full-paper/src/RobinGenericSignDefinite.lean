import RobinTopMode
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace X]
set_option maxHeartbeats 1000000

theorem generic_top_sign_definite (m : Measure X) (hm : m univ≠0) (J : H→L[ℝ] Lp ℝ 2 m) (μ : ℝ)
    (hAbs : ∀ x : H, endoGram J x=μ•x → ∃ y : H,J y=absLp m (J x) ∧ endoGram J y=μ•y)
    (hPos : ∀ x : H,x≠0→endoGram J x=μ•x→(∀ᵐ z ∂m,0≤J x z)→∀ᵐ z ∂m,0<J x z)
    (x : H) (hx0 : x≠0) (hx : endoGram J x=μ•x) :
    (∀ᵐ z ∂m,0<J x z) ∨ (∀ᵐ z ∂m,J x z<0) := by
  obtain ⟨y,habs,hyEig⟩ := hAbs x hx
  have hp : ∀ᵐ z ∂m, 0≤J (y+x) z := by
    filter_upwards [Lp.coeFn_add (J y) (J x),absLp_ae m (J x)] with z hz hza
    rw [map_add,hz,Pi.add_apply,habs,hza]
    linarith [neg_abs_le (J x z)]
  have hminus : ∀ᵐ z ∂m, 0≤J (y-x) z := by
    filter_upwards [Lp.coeFn_sub (J y) (J x),absLp_ae m (J x)] with z hz hza
    rw [map_sub,hz,Pi.sub_apply,habs,hza]
    exact sub_nonneg.mpr (le_abs_self _)
  have hCases : y+x=0 ∨ y-x=0 := by
    by_contra! hn
    have H1:=hPos (y+x) hn.1 (top_mode_plus hyEig hx) hp
    have H2:=hPos (y-x) hn.2 (top_mode_minus hyEig hx) hminus
    have hf : ∀ᵐ z ∂m,False := by
      filter_upwards [H1,H2,Lp.coeFn_add (J y) (J x),Lp.coeFn_sub (J y) (J x),absLp_ae m (J x)]
        with z h1 h2 h3 h4 h5
      rw [map_add,h3,Pi.add_apply,habs,h5] at h1
      rw [map_sub,h4,Pi.sub_apply,habs,h5] at h2
      by_cases h : 0≤J x z
      · rw [abs_of_nonneg h] at h2; linarith
      · rw [abs_of_neg (lt_of_not_ge h)] at h1; linarith
    have hzero := ae_iff.mp hf
    simp only [not_false_eq_true,Set.setOf_true] at hzero
    exact hm hzero
  rcases hCases with h | h
  · right
    have hyx : y=-x := eq_neg_of_add_eq_zero_left h
    have hY0 : y≠0 := by rw [hyx];exact neg_ne_zero.mpr hx0
    have hn : ∀ᵐ z ∂m,0≤J y z := by
      rw [habs]
      filter_upwards [absLp_ae m (J x)] with z hz
      rw [hz];exact abs_nonneg _
    have H := hPos y hY0 hyEig hn
    rw [hyx,map_neg] at H
    filter_upwards [H,Lp.coeFn_neg (J x)] with z hz hn
    rw [hn,Pi.neg_apply] at hz
    exact neg_pos.mp hz
  · left
    have hyx : y=x := sub_eq_zero.mp h
    have hn : ∀ᵐ z ∂m,0≤J x z := by
      rw [←hyx,habs]
      filter_upwards [absLp_ae m (J x)] with z hz
      rw [hz];exact abs_nonneg _
    exact hPos x hx0 hx hn

#print axioms generic_top_sign_definite
end RobinFull
