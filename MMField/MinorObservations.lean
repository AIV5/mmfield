module

public import MMField.MinorChange
public import MMField.DoubleRoots

@[expose] public section

/-! Each observed power depends on three moments of the original
stationary input. At a moving coordinate the same observation is a
scalar multiple of a power of the shifted diagonal. -/

noncomputable section
namespace MMField.Pencil
open LinearMap Module Submodule
variable {K : Type*} [Field K] {r m δ : ℕ} (C : Pencil K 3 m r)

def obs (i : Fin 3) (s : K) (j : ℕ) (x : C.off i) :=
  C.raw s (C.readPower i (j+1) (C.lift i s x))

theorem obs_scale (i) {s} (hs : C.regular s) (j) (x : C.off i) :
    C.scale s * C.obs i s j x =
    (C.shift s hs).X ((C.shift s hs).readPower i (j+1) (C.lift i s x)) := by
  rw [lift_read]
  rfl

theorem obs_power (i) {s} (hs : C.regular s) {x : C.off i}
    (hx : (C.shift s hs).Seen i (C.lift i s x)) (j : ℕ) (hj : j < 24) :
    C.obs i s j x = (j+1) • ((C.shift s hs).D i ^ j * C.obs i s 0 x) := by
  have he : C.scale s * C.obs i s j x =
      C.scale s * ((j+1) • ((C.shift s hs).D i ^ j * C.obs i s 0 x)) := by
    rw [C.obs_scale i hs j,mul_smul_comm,mul_left_comm (C.scale s),C.obs_scale i hs 0]
    exact hx.1 j hj
  funext t
  exact mul_left_cancel₀ (hs t) (congrFun he t)

theorem obs_detect (i) {s} (hs : C.regular s) {x : C.off i}
    (hx : (C.shift s hs).Seen i (C.lift i s x))
    (h : C.minor i * C.obs i s 0 x = 0) : x = 0 := by
  apply C.lift_inj i hs
  rw [map_zero]
  apply hx.2 (C.lift_zero i hs x)
  exact (congrArg (fun z => (C.shift s hs).minor i * z) (C.obs_scale i hs 0 x)).symm.trans
    ((C.shift_vanish hs i _).mpr h)

theorem obs_moments (i) (s : Fin 12 → K) (x : Fin 12 → C.off i)
    (h₀ : ∑ l, x l = 0) (h₁ : ∑ l, s l • x l = 0)
    (h₂ : ∑ l, (s l)^2 • x l = 0) (j) : ∑ l, C.obs i (s l) j (x l) = 0 := by
  let R := C.readPower i (j+1)
  let A := R.comp (C.join.comp (C.off i).subtype)
  let B := R.comp ((LinearMap.mulLeft K C.E).comp (C.join.comp (C.off i).subtype))
  have he (t : K) (y : C.off i) :
      C.obs i t j y = C.X (A y) + C.X (B (t • y)) -
        C.Y (A (t • y)) - C.Y (B (t^2 • y)) := by
    have hu : C.readPower i (j+1) (C.lift i t y) = A y + t • B y := by
      rw [lift_apply,scale,add_mul,one_mul,smul_mul_assoc,map_add,map_smul]
      rfl
    rw [obs,hu,raw_apply,map_add,map_add,smul_add]
    simp only [map_smul,sq,smul_smul]
    abel
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← map_sum,← map_sum,← map_sum,← map_sum,← map_sum,← map_sum,← map_sum,← map_sum,
    h₀,h₁,h₂]
  simp

theorem obs_independent (i) (s : Fin 12 → K) (hs : ∀ l, C.regular (s l))
    (hi : Function.Injective s) (x : Fin 12 → C.off i)
    (hx : ∀ l, (C.shift (s l) (hs l)).Seen i (C.lift i (s l) (x l)))
    (h : ∀ j : ℕ, j < 24 → ∑ l, C.obs i (s l) j (x l) = 0) : ∀ l, x l = 0 := by
  intro l
  apply C.obs_detect i (hs l) (hx l)
  funext t
  by_cases ht : C.minor i t = 0
  · rw [Pi.mul_apply,ht,zero_mul]
    rfl
  let z := fun a => (C.shift (s a) (hs a)).D i t
  have hz : Function.Injective z := fun _ _ he => hi (C.shift_separates i t ht _ _ he)
  have he := observation_injective z hz (fun a => C.obs i (s a) 0 (x a) t) (by
    intro j hj
    have hh := congrFun (h j hj) t
    rw [Finset.sum_apply] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro a _
    rw [C.obs_power i (hs a) (hx a) j hj,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply])
  rw [Pi.mul_apply,he l,mul_zero]
  rfl

end MMField.Pencil
