module

public import MMField.MakeChart
public import MMField.FourPower
public import MMField.LongSide

@[expose] public section

/-! All four products of a normalized two-column input, with every row of the
decoder retained. Coordinates are indexed from zero. -/

noncomputable section
namespace MMField
open LinearMap Module Submodule Normalize

structure Pencil (K : Type*) [Field K] (d m r : ℕ) where
  W : Vec K r →ₗ[K] (Fin (d+1) → Vec K m)
  X : Vec K m →ₗ[K] Vec K r
  Y : Vec K m →ₗ[K] Vec K r
  D : Fin d → Vec K r
  E : Vec K r
  B : Fin d → Vec K r
  wx : ∀ x, W (X x) = 0
  wy : ∀ x, W (Y x) = row (K:=K) 0 x
  dx : ∀ i x, W (D i * X x) = 0
  dy : ∀ i x, W (D i * Y x) = row (K:=K) i.succ x
  ex : ∀ x, W (E * X x) = row (K:=K) 0 x
  ey : ∀ x, W (E * Y x) = 0
  bx : ∀ i x, W (B i * X x) = row (K:=K) i.succ x
  by_zero : ∀ i x, W (B i * Y x) = 0

variable {K : Type*} [Field K] {d m r δ : ℕ}

theorem Scheme.pencil [Infinite K] (S : Scheme K (d+1) 2 m r) : Nonempty (Pencil K d m r) := by
  obtain ⟨u,v,hu,hv,hn⟩ := normalizer (k:=1) S
  let c := S.α (rect u v)
  let T := (LinearMap.mulLeft K c).comp S.β
  let D := fun a b => S.α (rect (basis u a) (basis v b)) / c
  let W := LinearMap.pi fun l => (out u l).comp S.W
  let X := fun j => T.comp (slot v j)
  have he (a b j x l) : W (D a b * X j x) l = if l = a ∧ b = j then x else 0 := by
    let A := rect (basis u a) (basis v b)
    have hh : D a b * X j x = S.α A * S.β (slot v j x) := by
      funext t
      change S.α A t / c t * (c t * S.β (slot v j x) t) = S.α A t * S.β (slot v j x) t
      by_cases h : c t = 0
      · simp [h,show S.α A t = 0 from hn t h _ _]
      · rw [← mul_assoc,div_mul_cancel₀ _ h]
    rw [hh]
    change out u l (S.W _) = _
    rw [S.eval,slot_eval _ hv]
    by_cases h : b = j <;> simp [h,out_rect hu]
  have hb (j x l) : W (X j x) l = if l = 0 ∧ j = 0 then x else 0 := by
    change out u l (S.W (S.α (rect u v) * S.β (slot v j x))) = _
    rw [S.eval]
    have ha := slot_eval (m:=m) u hv 0 j x
    rw [show basis v 0 = v by simp [basis]] at ha
    rw [ha]
    have h₀ : out u l (rect u x) = if l = 0 then x else 0 := by
      simpa [basis] using out_rect hu 0 l x
    by_cases hj : j = 0 <;> simp [hj,h₀,Ne.symm]
  refine ⟨⟨W,X 1,X 0,(fun i => D i.succ 0),D 0 1,(fun i => D i.succ 1),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;> intros <;> funext l <;>
      simp [hb,he,row,Pi.single_apply,eq_comm]

namespace Pencil
variable (C : Pencil K d m r)

theorem onto : Function.Surjective C.W := by
  intro x
  refine ⟨C.Y (x 0) + ∑ i : Fin d, C.D i * C.Y (x i.succ),?_⟩
  rw [map_add,map_sum,C.wy]
  simp_rw [C.dy]
  have hh : ∑ j : Fin (d+1), row (K:=K) j (x j) = x := by
    funext l
    simp [Finset.sum_apply,row,Pi.single_apply]
  rwa [Fin.sum_univ_succ] at hh

theorem kdim (hδ : r = (d+1+2)*m+δ) : finrank K (ker C.W) = 2*m+δ := by
  have he := C.W.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr C.onto,finrank_top,
    show finrank K (Fin (d+1) → Vec K m) = (d+1)*m by simp [Vec,finrank_pi_fintype],
    show finrank K (Vec K r) = r by simp [Vec]] at he
  rw [Nat.add_mul] at hδ
  omega

theorem inj : Function.Injective C.X := by
  intro x y he
  have hh := congrArg (fun z => C.W (C.E*z) 0) he
  simpa [C.ex,row] using hh

def normal : Normal K d 1 m r d where
  W := { toFun := fun x => Matrix.of (C.W x)
         map_add' := by intro x y; rw [map_add]; rfl
         map_smul' := by intro c x; rw [map_smul]; rfl }
  π := { toFun := fun A i => A i.succ
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
  X := C.X.comp (LinearMap.proj 0)
  Y := C.Y
  D := C.D
  E := fun _ => C.E
  onto := by
    intro Z
    obtain ⟨x,hx⟩ := C.onto (fun i j => Z i j)
    exact ⟨x,congrArg Matrix.of hx⟩
  inj := by
    intro x y he
    funext j
    rw [show j = 0 by omega]
    exact C.inj he
  wx := fun x => congrArg Matrix.of (C.wx (x 0))
  dx := fun i x => congrArg Matrix.of (C.dx i (x 0))
  ex := by
    intro j x
    rw [show j = 0 by omega]
    exact congrArg Matrix.of ((C.ex _).trans (C.wy _).symm)
  py := by
    intro x
    funext i
    change C.W (C.Y x) i.succ = 0
    simp [C.wy,row]
  dy := by
    intro i x
    funext j
    change C.W (C.D i * C.Y x) j.succ = _
    simp [C.dy,row,Pi.single_apply]

theorem jdim (hδ : r = (d+1+2)*m+δ) :
    finrank K C.normal.J = finrank K (Vec K m) + δ := by
  have hh := C.normal.dim
  rw [show finrank K (Vec K m) = m by simp [Vec]]
  rw [Nat.add_mul] at hδ
  omega

def minor (i) := C.B i - C.E*C.D i

def Small (b : ℕ) := ∀ i, OnLarge K b (fun x => C.D i*C.X x ∈ LinearMap.range C.X)

theorem small_many (hd : 4 ≤ d) (hδ : r = (d+1+2)*m+δ) : C.Small (2*δ) := by
  intro i
  obtain ⟨R,hR⟩ := C.X.exists_leftInverse_of_injective (ker_eq_bot.mpr C.inj)
  have he : C.normal.one = C.X := by ext x; simp [Normal.one,normal,row]
  have h := C.normal.one_near hd (C.jdim hδ) R (by
    intro x
    rw [he]; exact DFunLike.congr_fun hR x) i
  rw [he] at h
  exact h.mono (fun x hx => ⟨_,hx.symm⟩)

end Pencil
end MMField
