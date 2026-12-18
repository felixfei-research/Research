import MZFilteredContourGraphDraft

open MeasureTheory Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace MZResidue

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

def SymbolDecay (b : ℝ) (k : ℕ) (V : ℂ → F) : Prop :=
  (∀ z,b≤z.re → AnalyticAt ℂ V z) ∧
    ∃ M≥0, ∀ z,b≤z.re → 1≤‖z‖ → ‖V z‖≤M/‖z‖^k

theorem SymbolDecay.contour {b : ℝ} {V : ℂ → F} (h : SymbolDecay b 4 V) :
    CausalContourAdmissible b V := by
  obtain ⟨ha,M,hM,h⟩ := h
  exact ⟨ha,M,hM,1,h⟩

theorem SymbolDecay.lower {b : ℝ} {V : ℂ → F} {k j : ℕ}
    (h : SymbolDecay b k V) (hj : j≤k) : SymbolDecay b j V := by
  obtain ⟨ha,M,hM,h⟩ := h
  refine ⟨ha,M,hM,?_⟩
  intro z hz hn
  exact (h z hz hn).trans (div_le_div_of_nonneg_left hM (by positivity) (pow_le_pow_right₀ hn hj))

theorem SymbolDecay.add {b : ℝ} {V W : ℂ → F} {k : ℕ}
    (hV : SymbolDecay b k V) (hW : SymbolDecay b k W) :
    SymbolDecay b k (fun z=>V z+W z) := by
  obtain ⟨ha,M,hM,hm⟩ := hV
  obtain ⟨hb,N,hN,hn⟩ := hW
  refine ⟨fun z hz => (ha z hz).add (hb z hz),M+N,add_nonneg hM hN,?_⟩
  intro z hz h1
  exact (norm_add_le _ _).trans ((add_le_add (hm z hz h1) (hn z hz h1)).trans_eq (by rw [add_div]))

theorem SymbolDecay.neg {b : ℝ} {V : ℂ → F} {k : ℕ} (h : SymbolDecay b k V) :
    SymbolDecay b k (fun z=>-V z) := by
  obtain ⟨ha,M,hM,hm⟩ := h
  exact ⟨fun z hz => (ha z hz).neg,M,hM,fun z hz h1 => by rw [norm_neg]; exact hm z hz h1⟩

theorem SymbolDecay.sub {b : ℝ} {V W : ℂ → F} {k : ℕ}
    (hV : SymbolDecay b k V) (hW : SymbolDecay b k W) :
    SymbolDecay b k (fun z=>V z-W z) := by
  simpa only [sub_eq_add_neg] using hV.add hW.neg

theorem SymbolDecay.clm {b : ℝ} {V : ℂ → F} {k : ℕ}
    (hV : SymbolDecay b k V) (L : F →L[ℂ] G) :
    SymbolDecay b k (fun z=>L (V z)) := by
  obtain ⟨ha,M,hM,hm⟩ := hV
  refine ⟨fun z hz => (L.analyticAt (V z)).comp (f:=V) (ha z hz),
    ‖L‖*M,by positivity,?_⟩
  intro z hz h1
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hm z hz h1) (norm_nonneg _)).trans_eq (by ring))

theorem SymbolDecay.inv_smul {b : ℝ} {V : ℂ → F} {k : ℕ}
    (hb : 0<b) (hV : SymbolDecay b k V) :
    SymbolDecay b (k+1) (fun z=>z⁻¹ • V z) := by
  obtain ⟨ha,M,hM,hm⟩ := hV
  have hpos (z : ℂ) (hz : b≤z.re) : z≠0 := by
    intro he; rw [he,Complex.zero_re] at hz; linarith
  refine ⟨fun z hz => (analyticAt_id.inv (hpos z hz)).smul (ha z hz),M,hM,?_⟩
  intro z hz h1
  rw [norm_smul,norm_inv]
  apply (mul_le_mul_of_nonneg_left (hm z hz h1) (by positivity)).trans_eq
  rw [pow_succ]; ring

theorem SymbolDecay.smul_shift {b : ℝ} {V : ℂ → F} {k : ℕ}
    (hV : SymbolDecay b (k+1) V) (c : ℂ) :
    SymbolDecay b k (fun z=>(z-c) • V z) := by
  obtain ⟨ha,M,hM,hm⟩ := hV
  refine ⟨fun z hz => (analyticAt_id.sub analyticAt_const).smul (ha z hz),
    (1+‖c‖)*M,by positivity,?_⟩
  intro z hz h1
  rw [norm_smul]
  have he : ‖z-c‖≤(1+‖c‖)*‖z‖ := (norm_sub_le _ _).trans (by nlinarith [norm_nonneg c])
  calc
    _ ≤ ((1+‖c‖)*‖z‖)*(M/‖z‖^(k+1)) := mul_le_mul he (hm z hz h1) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp [show ‖z‖≠0 by linarith]

theorem causalContourAdmissible_smulConst {b : ℝ} {V : ℂ → F}
    (hV : CausalContourAdmissible b V) (c : ℂ) :
    CausalContourAdmissible b (fun z=>c • V z) := by
  obtain ⟨ha,M,hM,R,hm⟩ := hV
  refine ⟨fun z hz => analyticAt_const.smul (ha z hz),‖c‖*M,by positivity,R,?_⟩
  intro z hz hR
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (hm z hz hR) (norm_nonneg _)).trans_eq (by ring)

#print axioms SymbolDecay.smul_shift
#print axioms SymbolDecay.inv_smul
end MZResidue
