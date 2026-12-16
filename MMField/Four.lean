module

public import MMField.PairLift
public import MMField.Narrow
public import MMField.Orbit

@[expose] public section

/-! The three directions of a 4 by 2 chart on the common kernel.
This kernel has dimension at least (2m - 19δ)/3. A coordinate section
is chosen only on that space. -/

noncomputable section
namespace MMField
open Module LinearMap Submodule

variable {K : Type*} [Field K] {m r δ : ℕ}

structure Four (K : Type*) [Field K] (m r δ : ℕ) where
  N : Normal K 3 1 m r 3
  B : Fin 3 → Vec K r
  R : Vec K r →ₗ[K] N.core.common
  dim : finrank K N.J = finrank K (Vec K m) + δ
  bx : ∀ i x, N.W (B i * N.X x) = N.W (N.D i * N.Y (x 0))
  rx : ∀ x : N.core.common, R (N.X x.val) = x
  pivot : ∀ a y, R (a*y) = R (a*N.X (R y).val)

theorem Scheme.four [Infinite K] (S : Scheme K 4 2 m r) (hδ : r = 6*m+δ) :
    Nonempty (Four K m r δ) := by
  obtain ⟨u,v,hu,hv,hn⟩ := Normalize.normalizer (p:=3) (k:=1) S
  obtain ⟨N,_,_,B,hB⟩ := S.normalize_all (p:=3) (k:=1) (Function.Embedding.refl (Fin 3))
    u v hu hv hn
  obtain ⟨R,hr,hp⟩ := diagonal_retraction (N.X.comp N.core.common.subtype)
    (N.inj.comp Subtype.val_injective)
  refine ⟨⟨N,fun i => B i 0,R,?_,fun i x => hB i 0 x,hr,hp⟩⟩
  have := N.dim
  rw [show finrank K (Vec K m) = m by simp [Vec]]
  omega

namespace Four
variable (C : Four K m r δ)

abbrev U := C.N.core.common
abbrev Input (K : Type*) (m : ℕ) := Fin 1 → Vec K m
def X := C.N.X.comp C.U.subtype
def T (i : Fin 3) := C.R.comp ((LinearMap.mulLeft K (C.N.D i)).comp C.X)
def Good (x : C.U) := ∀ i, C.N.D i * C.X x = C.X (C.T i x)

theorem udim : 2*m ≤ 3*finrank K C.U + 19*δ := by
  have hh := (C.N.core.three_bounds 0 C.dim).2
  rw [show finrank K (Input K m) = m by simp [Input,Vec,finrank_pi_fintype],
    show finrank K (Vec K m) = m by simp [Vec]] at hh
  unfold U
  omega

theorem good_large : OnLarge K (54*δ) C.Good := by
  obtain ⟨Q,hQ⟩ := C.N.lift_diagonals
  have he (j : Fin 3) : OnLarge K (18*δ)
      (fun x : C.U => C.N.D j * C.X x = C.X (C.T j x)) := by
    obtain ⟨i,hi⟩ := exists_ne j
    have hh := C.N.core.uncross C.dim hi (Q j) (Q i)
      (OnLarge.all (K:=K) (b:=0) (P:=fun _ : C.U => True) (fun _ => trivial))
      (fun x _ => C.N.lift_commute Q hQ i j x)
    rw [zero_add] at hh
    refine hh.mono ?_
    intro x hx
    let y : C.U := ⟨Q j x,hx.2⟩
    have hy : C.X y = C.N.D j * C.X x := hQ j x
    change _ = C.X (C.R (C.N.D j * C.X x))
    rw [← hy,show C.R (C.X y) = y from C.rx y]
  have ht := OnLarge.many he
  rw [Fintype.card_fin,show 3*(18*δ)=54*δ by omega] at ht
  exact ht

theorem T_comm (i j x) : C.T i (C.T j x) = C.T j (C.T i x) := by
  have hh (a b) : C.T a (C.T b x) = C.R (C.N.D a * (C.N.D b * C.X x)) :=
    (C.pivot _ _).symm
  rw [hh,hh,mul_left_comm]

end Four
end MMField
