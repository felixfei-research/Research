import GibbsFit
import GibbsNull
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
abbrev Block (k : ℕ) := Fin (k+1) → Bool
local notation "S" => @src k
local notation "T" => @dst k
local notation "A" => Block k → ℝ
theorem mean_add (r f h : A) : mean r (f+h) = mean r f + mean r h := by
  unfold mean
  simp [mul_add,Finset.sum_add_distrib]

def nullDirections (r : A) (W : Submodule ℝ A) : Submodule ℝ W where
  carrier := {f | ∀ q, Flow S T q → mean q f.val = mean r f.val}
  zero_mem' := by intro q _; simp [mean]
  add_mem' := by
    intro f g hf hg q hq
    change mean q (f.val+g.val) = mean r (f.val+g.val)
    rw [mean_add,mean_add,hf q hq,hg q hq]
  smul_mem' := by
    intro a f hf q hq
    change mean q (a • f.val) = mean r (a • f.val)
    rw [mean_smul,mean_smul,hf q hq]

noncomputable def exactBinaryObjective (r : A) (hr : Flow S T r) (f : A) : ℝ :=
  pressure S T (source_surjective k) r hr f - Real.log 2 + mean r f

theorem objectiveOfWordLimit (r : A) (hr : Flow S T r) (f : A) :
    Tendsto (fun n : ℕ => wordLogPartition f n / ((n:ℝ)+1) -
      Real.log 2 + mean r f) atTop (nhds (exactBinaryObjective r hr f)) := by
  have hh := (pressure_tendsto S T (source_surjective k) r hr f).comp
    (tendsto_add_atTop_nat 1)
  have hh' : Tendsto (fun n : ℕ => wordLogPartition f n / ((n:ℝ)+1)) atTop
      (nhds (pressure S T (source_surjective k) r hr f)) := by
    simpa [Function.comp_def, literal_binary_pressure_identification] using hh
  exact (hh'.sub tendsto_const_nhds).add tendsto_const_nhds

theorem exact_binary_finite_range_pressure_fit (r : A) (hr : Flow S T r)
    (hrp : ∀ e, 0 < r e) (W : Submodule ℝ A) :
    ∃ f : W, (∀ g : W, exactBinaryObjective r hr f.val ≤ exactBinaryObjective r hr g.val) ∧
      Tendsto (fun n : ℕ => wordLogPartition f.val n / ((n:ℝ)+1) -
        Real.log 2 + mean r f.val) atTop (nhds (exactBinaryObjective r hr f.val)) := by
  classical
  let N := nullDirections r W
  obtain ⟨U,hU⟩ := N.exists_isCompl
  let Z := U.map W.subtype
  have hsep (f : Z) (hf : f ≠ 0) :
      ∃ q, Flow S T q ∧ mean q f.val ≠ mean r f.val := by
    by_contra! hh
    obtain ⟨u,hu,heq⟩ := Submodule.mem_map.mp f.property
    have hn : u ∈ N := by
      intro q hq
      change mean q u.val = mean r u.val
      have he : u.val = f.val := heq
      rw [he]
      exact hh q hq
    have hzero : u = 0 := by
      have hm : u ∈ N ⊓ U := ⟨hn,hu⟩
      have hdis := hU.inf_eq_bot
      rw [hdis] at hm
      simpa using hm
    apply hf
    apply Subtype.ext
    rw [← heq,hzero]
    rfl
  obtain ⟨g,hg⟩ := exact_fit_on_distinguished_space S T
    (source_surjective k) r hr hrp Z hsep
  have gz : g.val ∈ W := by
    obtain ⟨u,_,he⟩ := Submodule.mem_map.mp g.property
    rw [← he]
    exact u.property
  let gW : W := ⟨g.val,gz⟩
  refine ⟨gW, ?_, objectiveOfWordLimit r hr g.val⟩
  intro f
  have hf : f ∈ N ⊔ U := by rw [hU.sup_eq_top]; trivial
  obtain ⟨n,hn,u,hu,hnu⟩ := Submodule.mem_sup.mp hf
  let z : Z := ⟨u.val, Submodule.mem_map.mpr ⟨u,hu,rfl⟩⟩
  have hnull : ∀ p, Flow S T p → mean p n.val = mean r n.val := hn
  have he : f.val = u.val + n.val := by
    rw [← hnu]
    exact add_comm _ _
  have heq : exactBinaryObjective r hr f.val = exactBinaryObjective r hr u.val := by
    unfold exactBinaryObjective
    rw [he, pressure_add_flow_constant r hr _ _ _ hnull, mean_add]
    ring
  rw [heq]
  have hh := hg z
  unfold exactBinaryObjective
  change _ ≤ _ at hh
  change pressure S T (source_surjective k) r hr g.val - Real.log 2 + mean r g.val ≤ _
  change pressure S T (source_surjective k) r hr g.val + mean r g.val ≤
    pressure S T (source_surjective k) r hr u.val + mean r u.val at hh
  linarith
noncomputable def wordBernoulliLogPartition {k : ℕ} (f : (Fin (k+1) → Bool) → ℝ) (n : ℕ) : ℝ :=
  Real.log ((2:ℝ) ^ (n+k+1))⁻¹ +
  Real.log (∑ u : Fin (n+k+1) → Bool,
    Real.exp (-(∑ i : Fin (n+1), f (fun j => u ⟨i.val+j.val, by omega⟩))))

theorem actual_bernoulli_pressure_objective (r : A) (hr : Flow S T r) (f : A) :
    Tendsto (fun n : ℕ => wordBernoulliLogPartition f n / ((n+k+1:ℕ):ℝ) + mean r f)
      atTop (nhds (exactBinaryObjective r hr f)) := by
  have hL := (pressure_tendsto S T (source_surjective k) r hr f).comp (tendsto_add_atTop_nat 1)
  have hW : Tendsto (fun n : ℕ => wordLogPartition f n / ((n:ℝ)+1)) atTop
      (nhds (pressure S T (source_surjective k) r hr f)) := by
    simpa [Function.comp_def,literal_binary_pressure_identification] using hL
  have hk : Tendsto (fun n : ℕ => (k:ℝ)/((n+k+1:ℕ):ℝ)) atTop (nhds 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (k+1))
  have hR : Tendsto (fun n : ℕ => ((n:ℝ)+1)/((n+k+1:ℕ):ℝ)) atTop (nhds 1) := by
    have he : (fun n : ℕ => ((n:ℝ)+1)/((n+k+1:ℕ):ℝ)) =
        (fun n : ℕ => 1 - (k:ℝ)/((n+k+1:ℕ):ℝ)) := by
      funext n
      have h : (0:ℝ) < ((n+k+1:ℕ):ℝ) := by exact_mod_cast (show 0 < n+k+1 by omega)
      field_simp [h.ne']
      push_cast
      ring
    rw [he]
    simpa using tendsto_const_nhds.sub hk
  have he : (fun n : ℕ => wordBernoulliLogPartition f n / ((n+k+1:ℕ):ℝ) + mean r f) =
      (fun n : ℕ => (wordLogPartition f n / ((n:ℝ)+1))*(((n:ℝ)+1)/((n+k+1:ℕ):ℝ)) -
        Real.log 2 + mean r f) := by
    funext n
    have h : (0:ℝ) < ((n+k+1:ℕ):ℝ) := by exact_mod_cast (show 0 < n+k+1 by omega)
    change (Real.log (((2:ℝ)^(n+k+1))⁻¹) + wordLogPartition f n) / _ + _ = _
    rw [Real.log_inv,Real.log_pow]
    have h₁ : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp [h.ne',h₁]
    ring
  rw [he]
  simpa [exactBinaryObjective] using ((hW.mul hR).sub tendsto_const_nhds).add tendsto_const_nhds

theorem exact_binary_fit_of_actual_bernoulli_pressure (r : A) (hr : Flow S T r)
    (hrp : ∀ e, 0 < r e) (W : Submodule ℝ A) :
    ∃ f : W, (∀ g : W, exactBinaryObjective r hr f.val ≤ exactBinaryObjective r hr g.val) ∧
      ∀ g : W, Tendsto (fun n : ℕ => wordBernoulliLogPartition g.val n /
        ((n+k+1:ℕ):ℝ) + mean r g.val) atTop (nhds (exactBinaryObjective r hr g.val)) := by
  obtain ⟨f,hf,-⟩ := exact_binary_finite_range_pressure_fit r hr hrp W
  exact ⟨f,hf,fun g => actual_bernoulli_pressure_objective r hr g.val⟩

#print axioms exact_binary_finite_range_pressure_fit
#print axioms exact_binary_fit_of_actual_bernoulli_pressure
end GibbsFit.Binary
