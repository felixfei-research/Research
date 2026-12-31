import EndoModeSumShift
import EndoDirichletDerivativeCoeffs
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000

def endoModeFreq (a : ℝ) (s : Bool) (n : ℕ) : ℝ := endoFrequency a (endoTrigIndex s n)

def endoMassCoeff {a b : ℝ} (s t : Bool) (u : endoRectH1 a b) (k : ℕ×ℕ) : ℝ :=
  ⟪endoModeLp a b s t k,endoRectMassMap a b u.val⟫_ℝ

theorem endo_dx_energy {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool)
    (u : endoRectH1 a b) (hu : s=true → EndoDirX u) :
    Summable (fun k : ℕ×ℕ => (endoModeFreq a s k.1*endoMassCoeff s t u k)^2) ∧
    (∑' k : ℕ×ℕ,(endoModeFreq a s k.1*endoMassCoeff s t u k)^2) = ‖endoRectDxMap a b u.val‖^2 := by
  let F : ℕ×ℕ→ℝ := fun k => (endoModeFreq a s k.1*endoMassCoeff s t u k)^2
  cases s with
  | false =>
    let G : ℕ×ℕ→ℝ := fun k => ⟪endoModeLp a b true t k,endoRectDxMap a b u.val⟫_ℝ^2
    have hG : Summable G := endo_mode_coeff_summable ha hb true t _
    have H0 (j : ℕ) : F (0,j)=0 := by simp [F,endoModeFreq,endoTrigIndex,endoFrequency]
    have HS := endo_sum_shift_x F (fun k=>sq_nonneg _) H0
    have HE (k : ℕ×ℕ) : F (k.1+1,k.2)=G k := by
      rcases k with ⟨i,j⟩
      unfold G F endoMassCoeff endoModeFreq
      rw [endo_neumann_dx_coeff_general ha u t i j]
      rw [neg_mul,neg_sq]
      rfl
    have hF := HS.1.mpr (hG.congr (fun k=>(HE k).symm))
    refine ⟨hF,?_⟩
    change (∑' k,F k)=_
    rw [HS.2 hF]
    simp_rw [HE]
    exact endo_mode_parseval ha hb true t _
  | true =>
    let G : ℕ×ℕ→ℝ := fun k => ⟪endoModeLp a b false t k,endoRectDxMap a b u.val⟫_ℝ^2
    have hG : Summable G := endo_mode_coeff_summable ha hb false t _
    have H0 (j : ℕ) : G (0,j)=0 := by simp [G,endo_dirichlet_dx_zero ha u (hu rfl) t j]
    have HS := endo_sum_shift_x G (fun k=>sq_nonneg _) H0
    have HE (k : ℕ×ℕ) : G (k.1+1,k.2)=F k := by
      rcases k with ⟨i,j⟩
      unfold G F endoMassCoeff endoModeFreq
      rw [endo_dirichlet_dx_coeff ha u (hu rfl) t i j]
      rfl
    refine ⟨(HS.1.mp hG).congr HE,?_⟩
    change (∑' k,F k)=_
    rw [←(endo_mode_parseval ha hb false t (endoRectDxMap a b u.val)),HS.2 hG]
    exact tsum_congr (fun k=>(HE k).symm)

theorem endo_dy_energy {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool)
    (u : endoRectH1 a b) (hu : t=true → EndoDirY u) :
    Summable (fun k : ℕ×ℕ => (endoModeFreq b t k.2*endoMassCoeff s t u k)^2) ∧
    (∑' k : ℕ×ℕ,(endoModeFreq b t k.2*endoMassCoeff s t u k)^2) = ‖endoRectDyMap a b u.val‖^2 := by
  let F : ℕ×ℕ→ℝ := fun k => (endoModeFreq b t k.2*endoMassCoeff s t u k)^2
  cases t with
  | false =>
    let G : ℕ×ℕ→ℝ := fun k => ⟪endoModeLp a b s true k,endoRectDyMap a b u.val⟫_ℝ^2
    have hG : Summable G := endo_mode_coeff_summable ha hb s true _
    have H0 (i : ℕ) : F (i,0)=0 := by simp [F,endoModeFreq,endoTrigIndex,endoFrequency]
    have HS := endo_sum_shift_y F (fun k=>sq_nonneg _) H0
    have HE (k : ℕ×ℕ) : F (k.1,k.2+1)=G k := by
      rcases k with ⟨i,j⟩
      unfold G F endoMassCoeff endoModeFreq
      rw [endo_neumann_dy_coeff_general hb u s i j]
      rw [neg_mul,neg_sq]
      rfl
    have hF := HS.1.mpr (hG.congr (fun k=>(HE k).symm))
    refine ⟨hF,?_⟩
    change (∑' k,F k)=_
    rw [HS.2 hF]
    simp_rw [HE]
    exact endo_mode_parseval ha hb s true _
  | true =>
    let G : ℕ×ℕ→ℝ := fun k => ⟪endoModeLp a b s false k,endoRectDyMap a b u.val⟫_ℝ^2
    have hG : Summable G := endo_mode_coeff_summable ha hb s false _
    have H0 (i : ℕ) : G (i,0)=0 := by simp [G,endo_dirichlet_dy_zero hb u (hu rfl) s i]
    have HS := endo_sum_shift_y G (fun k=>sq_nonneg _) H0
    have HE (k : ℕ×ℕ) : G (k.1,k.2+1)=F k := by
      rcases k with ⟨i,j⟩
      unfold G F endoMassCoeff endoModeFreq
      rw [endo_dirichlet_dy_coeff hb u (hu rfl) s i j]
      rfl
    refine ⟨(HS.1.mp hG).congr HE,?_⟩
    change (∑' k,F k)=_
    rw [←(endo_mode_parseval ha hb s false (endoRectDyMap a b u.val)),HS.2 hG]
    exact tsum_congr (fun k=>(HE k).symm)

def endoModeEigenvalue (a b : ℝ) (s t : Bool) (k : ℕ×ℕ) : ℝ :=
  (endoModeFreq a s k.1)^2+(endoModeFreq b t k.2)^2

theorem endo_diagonal_energy {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool)
    (u : endoRectH1 a b) (hx : s=true → EndoDirX u) (hy : t=true → EndoDirY u) :
    Summable (fun k => endoModeEigenvalue a b s t k*(endoMassCoeff s t u k)^2) ∧
    (∑' k,endoModeEigenvalue a b s t k*(endoMassCoeff s t u k)^2) =
      ‖endoRectDxMap a b u.val‖^2+‖endoRectDyMap a b u.val‖^2 := by
  obtain ⟨h1,H1⟩:=endo_dx_energy ha hb s t u hx
  obtain ⟨h2,H2⟩:=endo_dy_energy ha hb s t u hy
  have H (k : ℕ×ℕ) : endoModeEigenvalue a b s t k*(endoMassCoeff s t u k)^2 =
    (endoModeFreq a s k.1*endoMassCoeff s t u k)^2+(endoModeFreq b t k.2*endoMassCoeff s t u k)^2 := by
    unfold endoModeEigenvalue;ring
  refine ⟨(h1.add h2).congr (fun k=>(H k).symm),?_⟩
  simp_rw [H]
  rw [Summable.tsum_add h1 h2,H1,H2]
#print axioms endo_dx_energy
#print axioms endo_dy_energy
#print axioms endo_diagonal_energy
end EndoConnected
