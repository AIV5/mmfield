module

public import MMField.Diagonal
public import MMField.Blocks
public import MMField.Interpolation

@[expose] public section

/-! Eliminating a block of rows of the second input saves at least one
product per entry. This yields monotonicity of the excess above (p+q)m. -/

noncomputable section
namespace MMField
open Module

variable {K : Type*} [Field K] {p q k m : ℕ}

namespace Deletion

def stack (B : Mat K q m) (Z : Mat K k m) : Mat K (q+k) m :=
  Matrix.of (Fin.append B Z)

omit [Field K] in
@[simp] theorem stack_top (B : Mat K q m) (Z : Mat K k m) (i j) :
    stack B Z (Fin.castAdd k i) j = B i j := congrFun (Fin.append_left B Z i) j

omit [Field K] in
@[simp] theorem stack_bot (B : Mat K q m) (Z : Mat K k m) (i j) :
    stack B Z (Fin.natAdd q i) j = Z i j := congrFun (Fin.append_right B Z i) j

def topRows (k : ℕ) : Mat K q m →ₗ[K] Mat K (q+k) m where
  toFun B := stack B 0
  map_add' x y := by ext i j; cases i using Fin.addCases <;> simp
  map_smul' c x := by ext i j; cases i using Fin.addCases <;> simp

def botRows (q : ℕ) : Mat K k m →ₗ[K] Mat K (q+k) m where
  toFun Z := stack 0 Z
  map_add' x y := by ext i j; cases i using Fin.addCases <;> simp
  map_smul' c x := by ext i j; cases i using Fin.addCases <;> simp

def pad (k : ℕ) : Mat K p q →ₗ[K] Mat K p (q+k) where
  toFun A := join A 0
  map_add' x y := by ext i j; cases j using Fin.addCases <;> simp
  map_smul' c x := by ext i j; cases j using Fin.addCases <;> simp

theorem product (A : Mat K p q) (B : Mat K q m) (Z : Mat K k m) :
    pad k A * (topRows k B - botRows q Z) = A * B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp [pad,topRows,botRows,Matrix.mul_apply]

theorem cancel {r : ℕ} (b : Fin r → Mat K (q+k) m →ₗ[K] K)
    (hi : Function.Injective (LinearMap.pi b)) :
    ∃ (t : Fin (k*m) → Fin r) (Z : Mat K q m →ₗ[K] Mat K k m),
      Function.Injective t ∧ ∀ i B, b (t i) (topRows k B - botRows q (Z B)) = 0 := by
  let f := fun i => (b i).comp (botRows q : Mat K k m →ₗ[K] Mat K (q+k) m)
  have hsep : ∀ x, (∀ i, f i x = 0) → x = 0 := by
    intro x hx
    have hz : botRows q x = 0 := hi (by rw [map_zero]; exact funext hx)
    ext i j
    simpa [botRows] using congrArg (fun M => M (Fin.natAdd q i) j) hz
  obtain ⟨t,ht⟩ := samples f hsep (show finrank K (Mat K k m) = k*m by
    simp [Mat, finrank_matrix])
  let e := LinearEquiv.ofBijective (LinearMap.pi fun i => f (t i)) ht
  let g := LinearMap.pi fun i => (b (t i)).comp (topRows k : Mat K q m →ₗ[K] _)
  refine ⟨t,e.symm.toLinearMap.comp g,?_,?_⟩
  · intro i j he
    obtain ⟨x,hx⟩ := ht.2 (fun l => if l = i then 1 else 0)
    have h₁ := congrFun hx i
    have h₂ := congrFun hx j
    dsimp only at h₁ h₂
    by_contra hn
    simp [he] at h₁
    simp [Ne.symm hn] at h₂
    exact one_ne_zero (h₁.symm.trans h₂)
  · intro i B
    rw [map_sub, sub_eq_zero]
    exact (congrFun (e.apply_symm_apply (g B)) i).symm

end Deletion
open Deletion

theorem rank_delete (K : Type*) [Field K] {p : ℕ} (hp : 0 < p) (q k m : ℕ) :
    rank K p q m + k*m ≤ rank K p (q+k) m := by
  classical
  let r := rank K p (q+k) m
  obtain ⟨a,b,C,h⟩ := optimal K p (q+k) m
  let S : Scheme K p (q+k) m r :=
    ⟨LinearMap.pi a,LinearMap.pi b,decode C, fun A B => (h A B).symm⟩
  obtain ⟨t,Z,ht,hZ⟩ := cancel b (S.β_injective hp)
  let keep := (Finset.univ.image t)ᶜ
  have hc : Fintype.card keep + k*m = r := by
    have hh := Finset.card_add_card_compl (Finset.univ.image t)
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin] at hh
    rw [Fintype.card_coe, Nat.add_comm]
    exact hh
  have hs : HasFormula K p q m (Fintype.card keep) := by
    let B' := topRows k - (botRows q).comp Z
    refine formula_of_fintype (ι := keep) rfl (fun i => (a i).comp (pad k))
      (fun i => (b i).comp B') (fun i => C i) ?_
    intro A B
    rw [← product A B (Z B), h]
    let F := fun i => (a i (pad k A) * b i (topRows k B - botRows q (Z B))) • C i
    refine Eq.trans ?_ (Finset.sum_subtype keep (p := fun i => i ∈ keep) (fun _ => Iff.rfl) F)
    apply Eq.symm
    apply Fintype.sum_subset
    intro i hi
    apply Finset.mem_compl.mpr
    intro he
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp he
    exact hi (by unfold F; rw [hZ, mul_zero, zero_smul])
  exact (Nat.add_le_add_right hs.rank_le _).trans hc.le

theorem rank_delete_left (K : Type*) [Field K] (p k : ℕ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    rank K p q m + k*m ≤ rank K (p+k) q m := by
  rw [rank_swap_first, rank_swap_first K (p+k)]
  exact rank_delete K hq p k m

end MMField
