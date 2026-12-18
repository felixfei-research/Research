import LyonsFiberSum
noncomputable section
namespace LyonsTransport
open Set Filter Matrix
open scoped BigOperators Kronecker Matrix.Norms.Operator
variable {d : ℕ}
local notation "W" => List (Fin d)

theorem color_length (x : List (A⊕A)) : (leftWord x).length+(rightWord x).length=(eraseColor x).length := by
  induction x with
  | nil => rfl
  | cons a x ih => cases a <;> simp [leftWord,rightWord,eraseColor] at * <;> omega

theorem fiber_sum_aggregate {α β : Type*} {f : α→ℂ} (h : Summable f) (g : α→β) :
    (∑' a, f a) = ∑' b, ∑' a : g ⁻¹' {b}, f a.val :=
  (h.hasSum.tsum_fiberwise g).tsum_eq.symm

theorem tagged_groupLike (q : W→ℝ) (hq : SignatureShuffle.GroupLike q) (u v : W) :
    (((taggedShuffle u v).map (fun x => (q (eraseColor x):ℂ))).sum) = (q u : ℂ)*q v := by
  have h := congrArg (fun x : ℝ => (x:ℂ)) (hq.2 u v).symm
  simp only [Complex.ofReal_mul] at h
  rw [← taggedShuffle_erase,List.map_map] at h
  exact (by
    have hh (l : List ℝ) : (↑l.sum:ℂ)=(l.map Complex.ofReal).sum := by
      induction l with
      | nil => simp
      | cons a u ih => simp [ih]
    rw [hh,List.map_map] at h
    exact h)

theorem shuffle_reindex_product {k l : ℕ} (B : Fin d → Mat k) (C : Fin d → Mat l)
    (a b : Fin (k+1)) (c e : Fin (l+1)) (q : W→ℝ) (hq : entireWords q)
    (hg : SignatureShuffle.GroupLike q) :
    (∑' u : W, wordMatrix B u a b*(q u:ℂ)) *
      (∑' v : W, wordMatrix C v c e*(q v:ℂ)) =
    ∑' w : W, wordProd (fun x => B x ⊗ₖ (1 : Mat l)+(1 : Mat k) ⊗ₖ C x) w (a,c) (b,e) * (q w:ℂ) := by
  let b₀ := fun u : W => wordMatrix B u a b
  let c₀ := fun v : W => wordMatrix C v c e
  let J : ℝ := max (↑(Finset.univ.sup fun i : Fin d => ‖B i‖₊))
    (↑(Finset.univ.sup fun i : Fin d => ‖C i‖₊))
  have hJ : 0≤J := le_max_of_le_left (by positivity)
  have Jb (i : Fin d) : ‖B i‖≤J :=
    (show ‖B i‖≤ ↑(Finset.univ.sup fun i : Fin d => ‖B i‖₊) from Finset.le_sup (f:=fun i => ‖B i‖₊) (Finset.mem_univ i)).trans (le_max_left ..)
  have Jc (i : Fin d) : ‖C i‖≤J :=
    (show ‖C i‖≤ ↑(Finset.univ.sup fun i : Fin d => ‖C i‖₊) from Finset.le_sup (f:=fun i => ‖C i‖₊) (Finset.mem_univ i)).trans (le_max_right ..)
  have Hb (w : W) : ‖b₀ w‖≤J^w.length :=
    (norm_entry_word _ _ _).trans (norm_wordMatrix _ J Jb _)
  have Hc (w : W) : ‖c₀ w‖≤J^w.length :=
    (norm_entry_word _ _ _).trans (norm_wordMatrix _ J Jc _)
  let f := fun x : List (Fin d⊕Fin d) => b₀ (leftWord x)*c₀ (rightWord x)*(q (eraseColor x):ℂ)
  have hf : Summable f := by
    apply Summable.of_norm
    apply (summable_colored_majorant q hq J hJ).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    unfold f
    rw [norm_mul,norm_mul,Complex.norm_real,mul_comm ‖q (eraseColor x)‖,← color_length,pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (Hb _) (Hc _) (norm_nonneg _) (by positivity))
      (norm_nonneg _)
  have hbS : Summable (fun u => b₀ u*(q u:ℂ)) := by
    apply Summable.of_norm
    apply (summable_word_majorant q hq J hJ).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro u
    rw [norm_mul,Complex.norm_real,mul_comm]
    exact mul_le_mul_of_nonneg_left (Hb _) (norm_nonneg _)
  have hcS : Summable (fun u => c₀ u*(q u:ℂ)) := by
    apply Summable.of_norm
    apply (summable_word_majorant q hq J hJ).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro u
    rw [norm_mul,Complex.norm_real,mul_comm]
    exact mul_le_mul_of_nonneg_left (Hc _) (norm_nonneg _)
  let merge : List (Fin d⊕Fin d) → W × W := fun x => (leftWord x,rightWord x)
  have hmerge (uv : W×W) : (∑' x : merge ⁻¹' {uv},f x.val) =
      (b₀ uv.1*(q uv.1:ℂ))*(c₀ uv.2*(q uv.2:ℂ)) := by
    rw [fiber_list_tsum merge (taggedShuffle uv.1 uv.2) uv (taggedShuffle_nodup _ _)
      (fun x => (taggedShuffle_mem_iff _ _ x).trans
        (show leftWord x=uv.1 ∧ rightWord x=uv.2 ↔ (leftWord x,rightWord x)=uv from ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩)) f]
    have Hu (x) (hx : x∈taggedShuffle uv.1 uv.2) :
        f x=b₀ uv.1*c₀ uv.2*(q (eraseColor x):ℂ) := by
      have hh := (taggedShuffle_mem_iff _ _ x).mp hx
      simp [f,hh.1,hh.2]
    rw [List.map_congr_left Hu,List.sum_map_mul_left,
      tagged_groupLike q hg]
    ring
  have hpaint (w : W) : (∑' x : eraseColor ⁻¹' {w},f x.val) =
      wordProd (fun x => B x ⊗ₖ (1 : Mat l)+(1 : Mat k) ⊗ₖ C x) w (a,c) (b,e) * (q w:ℂ) := by
    rw [fiber_list_tsum eraseColor (paint w) w (paint_nodup _) (paint_mem_iff _) f,word_tensor_expansion]
    have H (x) (hx : x∈paint w) : f x =
        (wordProd B (leftWord x) ⊗ₖ wordProd C (rightWord x)) (a,c) (b,e)*(q w:ℂ) := by
      unfold f b₀ c₀
      rw [(paint_mem_iff _ x).mp hx]
      rfl
    rw [List.map_congr_left H]
    let X := fun x : List (Fin d⊕Fin d) => wordProd B (leftWord x) ⊗ₖ wordProd C (rightWord x)
    have Hs (l : List (List (Fin d⊕Fin d))) :
        (l.map fun x => X x (a,c) (b,e) * (q w:ℂ)).sum =
          (l.map X).sum (a,c) (b,e) * (q w:ℂ) := by
      induction l with
      | nil => simp
      | cons z l ih => simp [ih,Matrix.add_apply,add_mul]
    exact Hs (paint w)
  have hprod : Summable (fun uv : W×W => (b₀ uv.1*(q uv.1:ℂ))*(c₀ uv.2*(q uv.2:ℂ))) := by
    have H := (hf.hasSum.tsum_fiberwise merge).summable
    simpa only [hmerge] using H
  change (∑' u, b₀ u*(q u:ℂ))*(∑' v, c₀ v*(q v:ℂ)) = _
  rw [hbS.tsum_mul_tsum hcS hprod]
  calc
    _ = ∑' uv, ∑' x : merge ⁻¹' {uv},f x.val := (tsum_congr hmerge).symm
    _ = ∑' x, f x := (fiber_sum_aggregate hf merge).symm
    _ = ∑' w, ∑' x : eraseColor ⁻¹' {w},f x.val := fiber_sum_aggregate hf eraseColor
    _ = _ := tsum_congr hpaint

#print axioms shuffle_reindex_product
end LyonsTransport
