import JungFinite
namespace TruncatedCircumradius
open Set
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
def fullEquidistant (K : Set V) (D : ℝ) : Prop :=
  ∃ z : Fin (Module.finrank ℝ V + 1) → V, (∀ i, z i ∈ K) ∧ ∀ i j, i ≠ j → dist (z i) (z j)=D

theorem compact_jung_upper_eq {K : Set V} (hK : IsCompact K) (hn : K.Nonempty)
    {D : ℝ} (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    2*circumradius K^2 ≤ D^2*(1-((Module.finrank ℝ V+1:ℕ):ℝ)⁻¹) ∧
    (2*circumradius K^2 = D^2*(1-((Module.finrank ℝ V+1:ℕ):ℝ)⁻¹) →
      fullEquidistant K D) := by
  obtain ⟨c,hc,hmin⟩ := exists_enclosing_center hK hn
  let S := contactVectors K c
  have hS : IsCompact S := (hK.inter_right (isClosed_eq
    (by fun_prop : Continuous (fun x : V => ‖x-c‖)) continuous_const)).image
    (continuous_id.sub continuous_const)
  have hconv := (compact_convexHull_of_compact hS).isClosed
  have hz := zero_mem_closed_contact_hull hK hn hmin
  rw [hconv.closure_eq] at hz
  obtain ⟨ι,hi,z,w,hzS,hind,hw,hs,hz⟩ := eq_pos_convex_span_of_mem_convexHull hz
  classical
  have hnon : Nonempty ι := by
    by_contra! h
    letI : IsEmpty ι := h
    simpa using hs
  letI := hnon
  let n := Module.finrank ℝ V + 1
  have hcard : Fintype.card ι ≤ n := hind.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hf (i : ι) : ∃ p : V, p ∈ K ∧ ‖p-c‖ = radiusFrom K c ∧ z i=p-c := by
    obtain ⟨p,⟨hp,hpn⟩,e⟩ := hzS (mem_range_self i)
    exact ⟨p,hp,hpn,e.symm⟩
  choose p hp hnR hpz using hf
  have hvR (i) : ‖z i‖ = circumradius K := by rw [hpz,hnR,hc]
  have hvD (i j) : ‖z i-z j‖ ≤ D := by
    rw [hpz,hpz,show p i-c-(p j-c)=p i-p j by abel,← dist_eq_norm]
    exact hd _ (hp _) _ (hp _)
  have H := finite_jung_ball w z hD hw hs hz hvR hvD
  have hcardpos : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card ι)
  have hN : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hle : (Fintype.card ι:ℝ) ≤ n := by exact_mod_cast hcard
  have H₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left (inv_anti₀ hcardpos hle) 1) (sq_nonneg D)
  refine ⟨H.1.trans H₂,?_⟩
  intro H₃
  have Hceq : Fintype.card ι = n := by
    by_contra Hne
    have hlt : (Fintype.card ι:ℝ) < n := by exact_mod_cast lt_of_le_of_ne hcard Hne
    have Hlt := mul_lt_mul_of_pos_left (sub_lt_sub_left (inv_strictAnti₀ hcardpos hlt) 1) (sq_pos_of_pos hD)
    exact (not_lt_of_ge H₃.ge) (H.1.trans_lt Hlt)
  have HEq : 2*circumradius K^2 = D^2*(1-(Fintype.card ι:ℝ)⁻¹) := by rw [Hceq]; exact H₃
  let E : Fin n ≃ ι := (Fintype.equivFinOfCardEq Hceq).symm
  refine ⟨p ∘ E,fun i => hp _,?_⟩
  intro i j hij
  have Hpair := H.2 HEq (E i) (E j) (fun e => hij (E.injective e))
  rw [hpz,hpz,show p (E i)-c-(p (E j)-c)=p (E i)-p (E j) by abel] at Hpair
  simpa [Function.comp_def,dist_eq_norm] using Hpair
end
end TruncatedCircumradius
