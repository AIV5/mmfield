module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Dimension counts for the commuting diagonal argument.
Only two or three distinguished rows are needed. -/

noncomputable section
namespace MMField
open Module LinearMap Submodule

def row {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {d : ℕ} (i : Fin d) :
    M →ₗ[K] (Fin d → M) := LinearMap.single K (fun _ => M) i

variable {K M J : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup J] [Module K J] {d k : ℕ}

structure Core (K M J : Type*) [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup J] [Module K J] (d k : ℕ) where
  F : Fin d → (Fin k → M) →ₗ[K] J
  G : Fin k → (Fin k → M) →ₗ[K] J
  B : Fin d → J →ₗ[K] (Fin d → M)
  A : Fin k → J →ₗ[K] (Fin d → M)
  cross : ∀ i j x, B i (F j x) = B j (F i x)
  split : ∀ i j x, A j (F i x) + B i (G j x) = row (K:=K) i (x j)

namespace Core
variable (C : Core K M J d k)

def total : (Fin d → J) →ₗ[K] (Fin d → M) :=
  ∑ i, (C.B i).comp (LinearMap.proj i)

theorem total_apply (v : Fin d → J) : C.total v = ∑ i, C.B i (v i) := by
  simp [total, LinearMap.sum_apply]

theorem total_row (i : Fin d) (v : J) : C.total (row (K:=K) i v) = C.B i v := by
  rw [total_apply]
  simp [row, LinearMap.single_apply, Pi.single_apply, apply_ite]

def rel (i j : Fin d) (x : Fin k → M) : LinearMap.ker C.total :=
  ⟨row (K:=K) i (C.F j x) - row (K:=K) j (C.F i x), by
    rw [LinearMap.mem_ker, map_sub, total_row, total_row, C.cross, sub_self]⟩

def take (i : Fin d) : LinearMap.ker C.total →ₗ[K] J :=
  (LinearMap.proj i).comp (LinearMap.ker C.total).subtype

theorem take_rel {i j : Fin d} (h : i ≠ j) (x : Fin k → M) :
    C.take i (C.rel i j x) = C.F j x := by
  simp [take, rel, row, h]

theorem take_other {i j l : Fin d} (h₁ : i ≠ j) (h₂ : i ≠ l) (x : Fin k → M) :
    C.take i (C.rel j l x) = 0 := by
  simp [take, rel, row, h₁, h₂]

variable [FiniteDimensional K J]

theorem three_kernel {i j l : Fin d} (h₁ : i ≠ j) (h₂ : i ≠ l) (h₃ : l ≠ j) :
    finrank K (LinearMap.range (C.F j) ⊔ LinearMap.range (C.F l) : Submodule K J) +
    finrank K (LinearMap.range (C.F j)) ≤ finrank K (LinearMap.ker C.total) := by
  have he (a : Fin d) (ha : i ≠ a) :
      LinearMap.range (C.F a) ≤ LinearMap.range (C.take i) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,C.take_rel ha x⟩
  let T := (C.take l).domRestrict (LinearMap.ker (C.take i))
  have hk : LinearMap.range (C.F j) ≤ LinearMap.range T := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨C.rel l j x, LinearMap.mem_ker.mpr (C.take_other h₂ h₁ x)⟩, C.take_rel h₃ x⟩
  rw [← (C.take i).finrank_range_add_finrank_ker]
  exact Nat.add_le_add (finrank_mono (sup_le (he j h₁) (he l h₂)))
    ((finrank_mono hk).trans T.finrank_range_le)

def images : Submodule K J := ⨆ i, LinearMap.range (C.F i)

theorem three_images (C : Core K M J 3 k) {i j l : Fin 3}
    (h₁ : i ≠ j) (h₂ : i ≠ l) (h₃ : l ≠ j)
    (h : finrank K (LinearMap.range (C.F i)) ≤ finrank K (LinearMap.range (C.F j))) :
    finrank K C.images ≤ finrank K (LinearMap.ker C.total) := by
  let V := (LinearMap.range (C.F j) ⊔ LinearMap.range (C.F l) : Submodule K J)
  have he : C.images ≤ V ⊔ LinearMap.range (C.F i) := by
    apply iSup_le
    intro a
    have ha : a = i ∨ a = j ∨ a = l := by omega
    rcases ha with rfl | rfl | rfl
    · exact le_sup_right
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
  apply (finrank_mono he).trans
  have ht := V.finrank_sup_add_finrank_inf_eq (LinearMap.range (C.F i))
  have hs : finrank K V + finrank K (LinearMap.range (C.F j)) ≤
      finrank K (LinearMap.ker C.total) := C.three_kernel h₁ h₂ h₃
  omega

theorem image_cost (C : Core K M J 3 k) :
    finrank K C.images ≤ finrank K (LinearMap.ker C.total) := by
  rcases le_total (finrank K (LinearMap.range (C.F 0)))
    (finrank K (LinearMap.range (C.F 1))) with h | h
  · exact C.three_images (l:=2) (by decide) (by decide) (by decide) h
  · exact C.three_images (l:=2) (by decide) (by decide) (by decide) h

omit [FiniteDimensional K J] in
theorem covered (j : Fin k) :
    LinearMap.range C.total ⊔ C.images.map (C.A j) = ⊤ := by
  let P := LinearMap.range C.total ⊔ C.images.map (C.A j)
  have hr (i : Fin d) (v : M) : row (K:=K) i v ∈ P := by
    let x := row (K:=K) (M:=M) j v
    have hx : x j = v := by simp [x,row]
    rw [← hx, ← C.split, add_comm]
    have hF : C.F i x ∈ C.images :=
      (le_iSup (fun i => LinearMap.range (C.F i)) i) (LinearMap.mem_range_self _ x)
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, C.total_row i (C.G j x)⟩)
      (Submodule.mem_sup_right ⟨_,hF,rfl⟩)
  apply top_unique
  intro x _
  have hx : ∑ i, row (K:=K) i (x i) = x := by
    funext l
    simp [Finset.sum_apply,row,Pi.single_apply]
  rw [← hx]
  exact Submodule.sum_mem _ (fun i _ => hr i (x i))

variable [FiniteDimensional K M]
theorem three (C : Core K M J 3 k) (j : Fin k) : finrank K M ≤ finrank K J := by
  have ht := (LinearMap.range C.total).finrank_sup_add_finrank_inf_eq (C.images.map (C.A j))
  rw [C.covered j, finrank_top] at ht
  have hx := C.total.finrank_range_add_finrank_ker
  have hy := (Submodule.finrank_map_le (C.A j) C.images).trans C.image_cost
  simp only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at ht hx
  omega

/-- For two distinguished rows and two positive inner indices, encode
one copy of the input in a kernel and an image of the same map. -/
theorem two (C : Core K M J 2 2) : finrank K M ≤ finrank K J := by
  let U := (Fin 2 → M)
  let F : U →ₗ[K] (Fin 2 → J) :=
    (row 0).comp (C.F 1) - (row 1).comp (C.F 0)
  have hc : ∀ x, F x ∈ LinearMap.ker C.total := fun x => (C.rel 0 1 x).property
  let G : U →ₗ[K] (Fin 2 → J) := LinearMap.pi C.G
  let H := (F.codRestrict _ hc).prod (C.total.rangeRestrict.comp G)
  have hi : Function.Injective H := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hz : F x = 0 := congrArg (fun y => y.1.val) hx
    have hg : C.total (G x) = 0 := congrArg (fun y => y.2.val) hx
    have hf1 : C.F 1 x = 0 := by
      simpa [F,row] using congrFun hz 0
    have hf0 : C.F 0 x = 0 := by
      simpa [F,row] using congrFun hz 1
    have h₀ := C.split 0 0 x
    have h₁ := C.split 1 1 x
    rw [hf0,map_zero,zero_add] at h₀
    rw [hf1,map_zero,zero_add] at h₁
    rw [C.total_apply, Fin.sum_univ_two] at hg
    change C.B 0 (C.G 0 x) + C.B 1 (C.G 1 x) = 0 at hg
    rw [h₀,h₁] at hg
    funext j
    change x j = (0 : M)
    have jj : j = 0 ∨ j = 1 := by omega
    rcases jj with rfl | rfl
    · simpa [row] using congrFun hg 0
    · simpa [row] using congrFun hg 1
  have he := finrank_le_finrank_of_injective hi
  rw [finrank_prod, add_comm, C.total.finrank_range_add_finrank_ker] at he
  simp [U,finrank_pi_fintype] at he
  omega

theorem one (C : Core K M J 1 1) : finrank K M ≤ 2 * finrank K J := by
  let H := (C.F 0).prod (C.G 0)
  have hi : Function.Injective H := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have he := C.split 0 0 x
    have hf : C.F 0 x = 0 := congrArg Prod.fst hx
    have hg : C.G 0 x = 0 := congrArg Prod.snd hx
    rw [hf,hg,map_zero,map_zero,zero_add] at he
    funext i
    have h : i = 0 := by omega
    subst i
    simpa [row] using congrFun he.symm 0
  have he := finrank_le_finrank_of_injective hi
  simpa [finrank_pi_fintype,finrank_prod,two_mul] using he

end Core
end MMField
