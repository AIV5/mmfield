module

public import MMField.LargeKernel
public import MMField.Diagonal

@[expose] public section

/-! A coordinate system for a normalized matrix multiplication algorithm.
For each output row a, applying the diagonal (a,b) and reading row a
recovers input slot b. The same readout works for all a. -/

noncomputable section
namespace MMField
open Module LinearMap Submodule

structure Chart (K : Type*) [Field K] (p q m r : ℕ) [NeZero p] [NeZero q] where
  D : Fin p → Fin q → Vec K r
  X : Fin q → Vec K m →ₗ[K] Vec K r
  W : Fin p → Vec K r →ₗ[K] Vec K m
  eval : ∀ a b j x l, W l (D a b * X j x) = if l = a ∧ b = j then x else 0
  base : ∀ j x l, W l (X j x) = if l = 0 ∧ j = 0 then x else 0
  row : Fin 3 ↪ Fin p
  col : Fin 2 ↪ Fin q
  col_ne : ∀ i, col i ≠ 0

namespace Chart
variable {K : Type*} [Field K] {p q m r δ : ℕ} [NeZero p] [NeZero q]
  (C : Chart K p q m r)

abbrev Inputs (K : Type*) (q m : ℕ) := Fin q → Vec K m

theorem spare (a b : Fin p) : ∃ i, C.row i ≠ a ∧ C.row i ≠ b := by
  have ha := C.row.injective.ne (show (0:Fin 3) ≠ 1 by decide)
  have hb := C.row.injective.ne (show (0:Fin 3) ≠ 2 by decide)
  have hc := C.row.injective.ne (show (1:Fin 3) ≠ 2 by decide)
  by_contra! h
  grind

def other (a : Fin p) := C.row (C.spare a 0).choose

theorem other_ne (a : Fin p) : C.other a ≠ a := (C.spare a 0).choose_spec.1
theorem other_pos (a : Fin p) : C.other a ≠ 0 := (C.spare a 0).choose_spec.2

include C in
theorem unused (b : Fin q) : ∃ j, j ≠ 0 ∧ j ≠ b := by
  by_cases h : C.col 0 = b
  · exact ⟨C.col 1,C.col_ne _,h ▸ C.col.injective.ne (show (1:Fin 2) ≠ 0 by decide)⟩
  · exact ⟨C.col 0,C.col_ne _,h⟩

def op (a : Fin p) (b : Fin q) := LinearMap.mulLeft K (C.D a b)
def read (a : Fin p) (b : Fin q) := (C.W a).comp (C.op a b)
def encode : Inputs K q m →ₗ[K] Vec K r := ∑ j, (C.X j).comp (LinearMap.proj j)
def output := LinearMap.pi C.W
abbrev null := ker C.output

theorem read_encode (a b) (x : Inputs K q m) : C.read a b (C.encode x) = x b := by
  have hh (j) : C.read a b (C.X j (x j)) = if b = j then x j else 0 := by
    change C.W a (C.D a b * C.X j (x j)) = _
    simp [C.eval]
  simp only [encode, LinearMap.sum_apply, comp_apply, map_sum,LinearMap.proj_apply, hh]
  simp

theorem annihilate {a l : Fin p} (hne : l ≠ a) (b) {v} (h : v ∈ LinearMap.range C.encode) :
    C.W l (C.D a b * v) = 0 := by
  obtain ⟨x,rfl⟩ := h
  simp [encode,LinearMap.sum_apply,Finset.mul_sum,map_sum,C.eval,hne]

theorem output_encode (x : Inputs K q m) (l) :
    C.W l (C.encode x) = if l = 0 then x 0 else 0 := by
  by_cases hl : l = 0 <;> simp [encode,LinearMap.sum_apply,map_sum,C.base,hl]

theorem output_onto : Function.Surjective C.output := by
  intro Z
  refine ⟨∑ a, C.D a 0 * C.X 0 (Z a),?_⟩
  funext l
  change C.W l _ = _
  simp [map_sum,C.eval]

theorem null_dim (hδ : r = (p+q)*m + δ) : finrank K C.null = q*m+δ := by
  have h := C.output.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr C.output_onto,finrank_top] at h
  have h₁ : finrank K (Fin p → Vec K m) = p*m := by simp [Vec,finrank_pi_fintype]
  have h₂ : finrank K (Vec K r) = r := by simp [Vec]
  rw [h₁,h₂] at h
  rw [Nat.add_mul] at hδ
  unfold null
  omega

/-- After subtracting a lift of row zero, encoding lands in the decoder kernel. -/
def adjust (P : Vec K m →ₗ[K] Vec K r) : Inputs K q m →ₗ[K] Vec K r :=
  C.encode - P.comp (LinearMap.proj 0)

def liftZero (P : Vec K m →ₗ[K] Vec K r) : Prop :=
  ∀ x l, C.W l (P x) = if l = 0 then x else 0

theorem adjust_mem {P : Vec K m →ₗ[K] Vec K r} (hP : C.liftZero P) (x) :
    C.adjust P x ∈ C.null := by
  apply mem_ker.mpr
  funext l
  change C.W l (C.encode x - P (x 0)) = 0
  rw [map_sub,output_encode,hP,sub_self]

theorem adjust_first (P : Vec K m →ₗ[K] Vec K r) (x : Inputs K q m) (a)
    (h : C.read a 0 (P (x 0)) = 0) : C.read a 0 (C.adjust P x) = x 0 := by
  change C.read a 0 (C.encode x - P (x 0)) = _
  rw [map_sub,read_encode,h,sub_zero]

/-- A single successful readout controls the whole quotient of the kernel.
The statement returns a common subspace for use by different input maps. -/
theorem fill {P : Vec K m →ₗ[K] Vec K r} (hP : C.liftZero P) (hδ : r = (p+q)*m+δ)
    {b : ℕ} {R : Vec K m → Prop} (hR : OnLarge K b R) (a : Fin p)
    (ha : ∀ x, R x → C.read a 0 (P x) = 0) :
    ∃ U : Submodule K (Vec K r), U ≤ C.null ∧ finrank K C.null ≤ finrank K U + (δ+b) ∧
      ∀ v ∈ U, ∃ x, C.adjust P x = v ∧ R (x 0) := by
  obtain ⟨H,hd,hh⟩ := hR.pull (LinearMap.proj (0:Fin q) : Inputs K q m →ₗ[K] Vec K m)
  let G := (C.adjust P).domRestrict H
  have hi : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hz : C.adjust P x.val = 0 := hx
    have h₀ := C.adjust_first P x.val a (ha _ (hh x x.property))
    rw [hz,map_zero] at h₀
    change C.encode x.val - P (x.val 0) = 0 at hx
    rw [← h₀,map_zero,sub_zero] at hx
    apply Subtype.ext
    funext j
    rw [← C.read_encode a j x.val, hx,map_zero]
    rfl
  refine ⟨LinearMap.range G,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact C.adjust_mem hP x
  · rw [C.null_dim hδ,finrank_range_of_inj hi]
    rw [show finrank K (Inputs K q m) = q*m by simp [Inputs,Vec,finrank_pi_fintype]] at hd
    exact (Nat.add_le_add_right hd δ).trans (by rw [Nat.add_assoc,Nat.add_comm b δ])
  · rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl,hh x.val x.property⟩

end Chart
end MMField
