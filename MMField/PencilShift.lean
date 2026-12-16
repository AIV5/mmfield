module

public import MMField.Pencil

@[expose] public section

/-! Changing the inner direction by a scalar. The new input and its
diagonal translates depend quadratically on the scalar. -/

noncomputable section
namespace MMField.Pencil
open LinearMap Module Submodule Filter
variable {K : Type*} [Field K] {d m r δ b n : ℕ} (C : Pencil K d m r)

def scale (s : K) := (1 : Vec K r) + s • C.E
def num (s : K) (i) := C.D i + s • C.B i
def raw (s : K) := C.X - s • C.Y
def block (s : K) := (LinearMap.mulLeft K (C.scale s)).comp (C.raw s)
def side (s : K) (i) := (LinearMap.mulLeft K (C.num s i)).comp (C.raw s)
def regular (s : K) := ∀ t, C.scale s t ≠ 0

theorem regular_cofinite : ∀ᶠ s in cofinite, C.regular s := by
  apply eventually_all.mpr
  intro t
  have he : Jets.Spec (fun s => C.scale s t) 1 := by
    simpa [scale] using (Jets.Spec.const (1:K)).add (Jets.Spec.param.mul (Jets.Spec.const (C.E t)))
  exact he.nonzero one_ne_zero

theorem cancel {s} (hs : C.regular s) (a x : Vec K r) :
    a/C.scale s * (C.scale s*x) = a*x := by
  funext t
  change a t / C.scale s t * (C.scale s t * x t) = a t * x t
  rw [← mul_assoc,div_mul_cancel₀ _ (hs t)]

theorem raw_apply (s x) : C.raw s x = C.X x - s • C.Y x := rfl
theorem block_apply (s x) : C.block s x = C.scale s*C.raw s x := rfl
theorem side_apply (s i x) : C.side s i x = C.num s i*C.raw s x := rfl

theorem expand (a b : Vec K r) (s : K) (x) :
    (a+s • b)*C.raw s x = a*C.X x - s • (a*C.Y x - b*C.X x) - s • (s • (b*C.Y x)) := by
  rw [raw_apply,add_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_sub,
    mul_smul_comm,smul_sub,smul_sub]
  abel

def shift (s : K) (hs : C.regular s) : Pencil K d m r where
  W := C.W
  X := C.block s
  Y := (LinearMap.mulLeft K (C.scale s)).comp C.Y
  D := fun i => C.num s i / C.scale s
  E := C.E / C.scale s
  B := fun i => C.B i / C.scale s
  wx := by
    intro x
    rw [block_apply,scale,C.expand,one_mul,one_mul]
    simp [C.wx,C.wy,C.ex,C.ey]
  wy := by
    intro x
    change C.W (C.scale s*C.Y x) = _
    simp [scale,add_mul,C.ey,C.wy]
  dx := by
    intro i x
    rw [block_apply,C.cancel hs,num,C.expand]
    simp [C.dx,C.dy,C.bx,C.by_zero]
  dy := by
    intro i x
    change C.W (_ * (C.scale s*C.Y x)) = _
    rw [C.cancel hs,num,add_mul,smul_mul_assoc]
    simp [C.dy,C.by_zero]
  ex := by
    intro x
    rw [block_apply,C.cancel hs,raw_apply,mul_sub,mul_smul_comm]
    simp [C.ex,C.ey]
  ey := by
    intro x
    change C.W (_ * (C.scale s*C.Y x)) = _
    rw [C.cancel hs,C.ey]
  bx := by
    intro i x
    rw [block_apply,C.cancel hs,raw_apply,mul_sub,mul_smul_comm]
    simp [C.bx,C.by_zero]
  by_zero := by
    intro i x
    change C.W (_ * (C.scale s*C.Y x)) = _
    rw [C.cancel hs,C.by_zero]

theorem shift_minor {s} (hs : C.regular s) (i) (t) :
    (C.shift s hs).minor i t = C.minor i t / (C.scale s t)^2 := by
  have h := hs t
  simp only [shift,minor,Pi.div_apply,num,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    Pi.mul_apply,smul_eq_mul]
  field_simp
  simp only [scale,Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem shift_fixed {s} (hs : C.regular s) (i t) (h : C.minor i t = 0) :
    (C.shift s hs).D i t = C.D i t := by
  have he : C.B i t = C.E t * C.D i t := sub_eq_zero.mp h
  change C.num s i t / C.scale s t = _
  rw [div_eq_iff (hs t)]
  simp [scale,num,he]
  ring

theorem shift_separates (i t) (h : C.minor i t ≠ 0)
    {s u} (hs : C.regular s) (hu : C.regular u)
    (he : (C.shift s hs).D i t = (C.shift u hu).D i t) : s = u := by
  change C.num s i t / C.scale s t = C.num u i t / C.scale u t at he
  rw [div_eq_div_iff (hs t) (hu t)] at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (s-u)*C.minor i t = 0 from ?_)).resolve_right h
  simp only [scale,num,minor,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  linear_combination he

end MMField.Pencil
