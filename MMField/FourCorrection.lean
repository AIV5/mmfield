module

public import MMField.Four

@[expose] public section

/-! Correct the second input by one common linear map determined by
the pair relations. Its component in the common kernel remains free,
which makes it possible to zero the pivot coordinates. -/

noncomputable section
namespace MMField.Four
open Module LinearMap Submodule
variable {K : Type*} [Field K] {m r δ n : ℕ} (C : Four K m r δ)

def Y := C.N.Y.comp ((LinearMap.proj 0).comp C.U.subtype)
def G := C.Y - (LinearMap.mulLeft K (C.N.E 0)).comp C.X

def H (i : Fin 3) := (LinearMap.mulLeft K (C.N.D i)).comp C.Y -
  (LinearMap.mulLeft K (C.B i)).comp C.X - C.G.comp (C.T i)

theorem H_apply (i x) : C.H i x =
    C.N.D i * C.Y x - C.B i * C.X x - (C.Y (C.T i x) - C.N.E 0 * C.X (C.T i x)) := rfl

theorem H_null (i x) : C.N.W (C.H i x) = 0 := by
  have he (x) : C.N.W (C.N.E 0 * C.X x) = C.N.W (C.Y x) := C.N.ex 0 x.val
  have hb : C.N.W (C.B i * C.X x) = C.N.W (C.N.D i * C.Y x) := C.bx i x.val
  rw [H_apply,map_sub,map_sub,map_sub,he,hb,sub_self,sub_self,sub_self]

def cls (i : Fin 3) : C.U →ₗ[K] C.N.J :=
  (LinearMap.range C.N.xMap).mkQ.comp
    ((C.H i).codRestrict (ker C.N.W) (fun x => mem_ker.mpr (C.H_null i x)))

theorem cls_read {x} (hx : C.Good x) (i j) (ht : C.Good (C.T j x)) :
    C.N.core.B i (C.cls j x) =
    C.N.π (C.N.W (C.N.D i * (C.N.D j * C.Y x))) -
      row (K:=K) j ((C.T i x).val 0) - row (K:=K) i ((C.T j x).val 0) := by
  have hb (y : C.U) : C.N.W (C.B j * C.X y) = C.N.W (C.N.D j * C.Y y) := C.bx j y.val
  have he (y : C.U) : C.N.W (C.N.E 0 * C.X y) = C.N.W (C.Y y) := C.N.ex 0 y.val
  have hy (a y) : C.N.π (C.N.W (C.N.D a * C.Y y)) = row (K:=K) a (y.val 0) := C.N.dy a _
  have hp (y) : C.N.π (C.N.W (C.Y y)) = 0 := C.N.py _
  change C.N.π (C.N.W (C.N.D i * C.H j x)) = _
  rw [H_apply,mul_sub,mul_sub,mul_sub,mul_left_comm (C.N.D i) (C.B j),
    mul_left_comm (C.N.D i) (C.N.E 0),hx,ht,map_sub C.N.W,map_sub C.N.W,map_sub C.N.W,hb,he,
    map_sub,map_sub,map_sub,hy,hy,hp,sub_zero]

def second (v : C.U →ₗ[K] Input K m) := C.Y - C.N.X.comp v

theorem choose_corrector :
    ∃ v : C.U →ₗ[K] Input K m, (∀ x, C.R (C.second v x) = 0) ∧
      OnLarge K (510*δ) (fun x => C.Good x ∧ ∀ i, C.N.core.F i (v x) = C.cls i x) := by
  have hs := C.good_large.close C.T
  rw [Fintype.card_fin] at hs
  obtain ⟨v,hv⟩ := C.N.core.triple_lift C.dim C.cls hs (by
    intro x hx i j
    rw [C.cls_read hx.1 i j (hx.2 j),C.cls_read hx.1 j i (hx.2 i),mul_left_comm]
    abel)
  let u := C.R.comp (C.second v)
  let w := v + C.U.subtype.comp u
  refine ⟨w,?_,?_⟩
  · intro x
    have hh : C.second w x = C.second v x - C.X (u x) := by
      change C.Y x - C.N.X (v x + (u x).val) = C.Y x - C.N.X (v x) - C.N.X (u x).val
      rw [map_add,sub_add_eq_sub_sub]
    rw [hh,map_sub,show C.R (C.X (u x)) = u x from C.rx _]
    exact sub_self _
  · rw [show 510*δ = 2*(54*δ+3*(54*δ)+39*δ) by omega]
    refine hv.mono ?_
    intro x hx
    refine ⟨hx.1.1,?_⟩
    intro i
    change C.N.core.F i (v x + (u x).val) = _
    rw [map_add,C.N.core.zero_on,hx.2,add_zero]

def minor (i : Fin 3) := C.B i - C.N.E 0 * C.N.D i

variable (v : C.U →ₗ[K] Input K m)

def P (i : Fin 3) := (LinearMap.mulLeft K (C.N.D i)).comp (C.second v) -
  (C.second v).comp (C.T i)

theorem P_apply (i x) : C.P v i x = C.N.D i * C.second v x - C.second v (C.T i x) := rfl

theorem P_read (i x) : C.N.π (C.N.W (C.P v i x)) = row (K:=K) i (x.val 0) := by
  change C.N.π (C.N.W (C.N.D i * (C.N.Y (x.val 0) - C.N.X (v x)) -
    (C.N.Y ((C.T i x).val 0) - C.N.X (v (C.T i x))))) = _
  rw [mul_sub,map_sub C.N.W,map_sub C.N.W,map_sub C.N.W,C.N.dx,C.N.wx,sub_zero,sub_zero,map_sub,
    C.N.dy,C.N.py,sub_zero]

def error (i : Fin 3) := C.P v i - (LinearMap.mulLeft K (C.minor i)).comp C.X

theorem error_apply (i x) : C.error v i x = C.P v i x - C.minor i * C.X x := rfl

theorem error_mem {x} (hx : C.Good x) (i) (he : C.N.core.F i (v x) = C.cls i x) :
    C.error v i x ∈ LinearMap.range C.N.X := by
  let z : ker C.N.W := ⟨C.H i x,mem_ker.mpr (C.H_null i x)⟩
  let y : ker C.N.W := ⟨_,mem_ker.mpr (C.N.dx i (v x))⟩
  have hm : z-y ∈ LinearMap.range C.N.xMap := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (LinearMap.range C.N.xMap).mkQ (z-y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he.symm
  obtain ⟨u,hu⟩ := hm
  have hh : C.N.X u = C.H i x - C.N.D i * C.N.X (v x) := congrArg Subtype.val hu
  refine ⟨u + v (C.T i x),?_⟩
  rw [map_add,hh,H_apply,error_apply,P_apply,minor,sub_mul,mul_assoc,hx i]
  change _ = C.N.D i * (C.Y x - C.N.X (v x)) -
    (C.Y (C.T i x) - C.N.X (v (C.T i x))) - _
  rw [mul_sub]
  abel

end MMField.Four
