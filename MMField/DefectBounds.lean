module

public import MMField.Defect

@[expose] public section

/-! Quantitative versions of the two and three distinguished row arguments.
The proof for two rows uses transposition on the full kernel of sumF. -/

noncomputable section
namespace MMField.Core
open Module LinearMap Submodule

variable {K M J : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup J]
  [Module K J] {k δ : ℕ} (C : Core K M J 3 k)

abbrev I (i : Fin 3) := LinearMap.range (C.F i)
abbrev H (i : Fin 3) := ker (C.F i)

theorem triple (i j l : Fin 3) (a : i ≠ j) (b : i ≠ l) (c : j ≠ l) :
    (C.I i ⊔ C.I j : Submodule K J) ⊔ C.I l = C.images := by
  let L := fun i => C.I i
  have he (v : Fin 3) : v = i ∨ v = j ∨ v = l := by omega
  apply le_antisymm
  · exact sup_le (sup_le (le_iSup L i) (le_iSup L j)) (le_iSup L l)
  · apply iSup_le
    intro v
    rcases he v with rfl | rfl | rfl
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right

variable [FiniteDimensional K J] [FiniteDimensional K M]

/-- Project to the remaining position. In the kernel of this projection
we can use the full rank of the pair of maps, rather than a single rank. -/
theorem pair_cost (i j l : Fin 3) (a : i ≠ j) (b : i ≠ l) (c : j ≠ l) :
    finrank K (C.I i ⊔ C.I j : Submodule K J) + finrank K (Fin k → M) ≤
      finrank K (ker C.total) + finrank K (C.H i ⊓ C.H j : Submodule K (Fin k → M)) := by
  let f : (Fin k → M) →ₗ[K] (Fin 3 → J) :=
    (row i).comp (C.F j) - (row j).comp (C.F i)
  let g : (Fin k → M) →ₗ[K] ker C.total :=
    f.codRestrict _ (fun x => (C.rel i j x).property)
  have he : ker g = (C.H i ⊓ C.H j : Submodule K (Fin k → M)) := by
    ext x
    rw [Submodule.mem_inf, mem_ker, mem_ker, mem_ker]
    have hm : g x = 0 ↔ f x = 0 := Subtype.ext_iff
    rw [hm]
    constructor
    · intro h
      constructor
      · simpa [f,row,a] using congrFun h j
      · simpa [f,row,Ne.symm a] using congrFun h i
    · rintro ⟨hi,hj⟩
      simp [f,hi,hj]
  have hg : LinearMap.range g ≤ ker (C.take l) := by
    rintro _ ⟨x,rfl⟩
    exact mem_ker.mpr (C.take_other (Ne.symm b) (Ne.symm c) x)
  have hl (u : Fin 3) (hu : l ≠ u) : C.I u ≤ LinearMap.range (C.take l) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,C.take_rel hu x⟩
  have h₁ := finrank_mono (sup_le (hl i (Ne.symm b)) (hl j (Ne.symm c)))
  have h₂ := finrank_mono hg
  have h₃ := g.finrank_range_add_finrank_ker
  rw [he] at h₃
  have h₄ := (C.take l).finrank_range_add_finrank_ker
  omega

theorem two_pairs (i j l : Fin 3) (a : i ≠ j) (b : i ≠ l) (c : j ≠ l) :
    finrank K C.images + finrank K (Fin k → M) + 2 * finrank K (C.I i) ≤
      2 * finrank K (ker C.total) + finrank K C.common := by
  have ha := C.pair_cost i j l a b c
  have hb := C.pair_cost i l j b a (Ne.symm c)
  let R := (C.I i ⊔ C.I j : Submodule K J)
  let S := (C.I i ⊔ C.I l : Submodule K J)
  have hRS : R ⊔ S = C.images := by
    rw [← C.triple i j l a b c]
    unfold R S
    simp [sup_left_comm,sup_comm]
  have hrs := R.finrank_sup_add_finrank_inf_eq S
  rw [hRS] at hrs
  have hi := finrank_mono (show C.I i ≤ R ⊓ S from le_inf le_sup_left le_sup_left)
  let P := (C.H i ⊓ C.H j : Submodule K (Fin k → M))
  let T := (C.H i ⊓ C.H l : Submodule K (Fin k → M))
  have hPT : P ⊓ T ≤ C.common := by
    intro x hx
    apply mem_ker.mpr
    funext u
    have hu : u = i ∨ u = j ∨ u = l := by omega
    rcases hu with rfl | rfl | rfl
    · exact mem_ker.mp hx.1.1
    · exact mem_ker.mp hx.1.2
    · exact mem_ker.mp hx.2.2
  have ht := P.finrank_sup_add_finrank_inf_eq T
  have hv := finrank_mono (show P ⊔ T ≤ C.H i from sup_le inf_le_left inf_le_left)
  have hw := finrank_mono hPT
  have hz : finrank K (C.I i) + finrank K (C.H i) = finrank K (Fin k → M) :=
    (C.F i).finrank_range_add_finrank_ker
  unfold R S at hrs hi
  unfold P T at ht hv hw
  omega

theorem three_bounds (j : Fin k) (hδ : finrank K J = finrank K M + δ) :
    finrank K (ker C.sumF) ≤ 3 * finrank K C.common + 18*δ ∧
    3 * finrank K (Fin k → M) ≤ 3 * finrank K C.common + finrank K M + 19*δ := by
  have h₀ := C.two_pairs 0 1 2 (by decide) (by decide) (by decide)
  have h₁ := C.two_pairs 1 2 0 (by decide) (by decide) (by decide)
  have h₂ := C.two_pairs 2 0 1 (by decide) (by decide) (by decide)
  have ht := (C.I 0).finrank_sup_add_finrank_inf_eq (C.I 1)
  have hu := (C.I 0 ⊔ C.I 1 : Submodule K J).finrank_sup_add_finrank_inf_eq (C.I 2)
  rw [C.triple 0 1 2 (by decide) (by decide) (by decide)] at hu
  have hv := (LinearMap.range C.total).finrank_sup_add_finrank_inf_eq (C.images.map (C.A j))
  rw [C.covered j,finrank_top] at hv
  have hw := Submodule.finrank_map_le (C.A j) C.images
  have hx := C.total.finrank_range_add_finrank_ker
  have hy := C.sumF.finrank_range_add_finrank_ker
  rw [sumF_range] at hy
  have hz := C.images.finrank_le
  have hM : finrank K (Fin 3 → M) = 3 * finrank K M := by simp [finrank_pi_fintype]
  have hJ : finrank K (Fin 3 → J) = 3 * finrank K J := by simp [finrank_pi_fintype]
  have hT : finrank K (Fin 3 → Fin k → M) = 3 * finrank K (Fin k → M) := by
    simp [finrank_pi_fintype]
  omega

theorem two_bounds (C : Core K M J 2 2) (hδ : finrank K J = finrank K M + δ) :
    finrank K (ker C.sumF) ≤ 2 * finrank K C.common + 4*δ ∧
    3 * finrank K M ≤ 2 * finrank K C.common + 5*δ ∧
    finrank K (LinearMap.range C.total) ≤ finrank K C.common + 2*δ := by
  let F : (Fin 2 → M) →ₗ[K] (Fin 2 → J) :=
    (row 0).comp (C.F 1) - (row 1).comp (C.F 0)
  have hi : LinearMap.range F ≤ ker C.total := by
    rintro _ ⟨x,rfl⟩
    exact (C.rel 0 1 x).property
  have he : ker F = C.common := by
    ext x
    rw [mem_ker,mem_ker]
    constructor
    · intro hx
      funext i
      have hv : i = 0 ∨ i = 1 := by omega
      rcases hv with rfl | rfl
      · simpa [F,row,stack] using congrFun hx 1
      · simpa [F,row,stack] using congrFun hx 0
    · intro hx
      have hf (i) : C.F i x = 0 := congrFun hx i
      simp [F,hf]
  have ha := F.finrank_range_add_finrank_ker
  rw [he] at ha
  have hb := finrank_mono hi
  have hc := C.total.finrank_range_add_finrank_ker
  have hd := C.sumF_kernel_le
  have hf := C.sumF.finrank_range_add_finrank_ker
  have hg := (LinearMap.range C.sumF).finrank_le
  simp only [finrank_pi_fintype, Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    at ha hc hf
  omega

end MMField.Core
