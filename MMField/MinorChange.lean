module

public import MMField.MinorTrack

@[expose] public section

/-! Compare the stationary spaces at different parameters inside
one fixed copy of the input. -/

noncomputable section
namespace MMField.Pencil
open LinearMap Module Submodule
variable {K : Type*} [Field K] {r m δ : ℕ} (C : Pencil K 3 m r)

def shear (s : K) : Module.End K (Pair K m) :=
  LinearMap.prod (LinearMap.fst K (Vec K m) (Vec K m) - s • LinearMap.snd K _ _) (LinearMap.snd K _ _)

theorem shear_apply (s : K) (z : Pair K m) : shear s z = (z.1-s • z.2,z.2) := rfl

theorem shear_inj (s : K) : Function.Injective (shear (m:=m) s) := by
  intro x y he
  have hh := congrArg Prod.snd he
  change x.2 = y.2 at hh
  have hx : x.1-s • x.2 = y.1-s • y.2 := congrArg Prod.fst he
  rw [hh] at hx
  exact Prod.ext (sub_left_inj.mp hx) hh

theorem shift_join {s} (hs : C.regular s) (z) :
    (C.shift s hs).join z = C.scale s * C.join (shear s z) := by
  change C.scale s*C.Y z.1 + C.block s z.2 = _
  rw [block_apply,raw_apply,shear_apply,join_apply]
  dsimp only
  rw [map_sub, map_smul,← mul_add]
  congr 1
  abel

theorem shift_vanish {s} (hs : C.regular s) (i) (v) :
    (C.shift s hs).minor i * (C.scale s * v) = 0 ↔ C.minor i*v = 0 := by
  constructor
  · intro h
    funext t
    have hh := congrFun h t
    simp only [Pi.mul_apply,shift_minor,Pi.zero_apply,div_mul_eq_mul_div,
      div_eq_zero_iff,pow_ne_zero _ (hs t),or_false] at hh
    rcases mul_eq_zero.mp hh with h₀|h₀
    · exact mul_eq_zero_of_left h₀ _
    · exact mul_eq_zero_of_right _ ((mul_eq_zero.mp h₀).resolve_left (hs t))
  · intro h
    funext t
    have hh : C.minor i t * v t = 0 := congrFun h t
    rw [Pi.mul_apply,Pi.mul_apply,C.shift_minor,Pi.zero_apply]
    rcases mul_eq_zero.mp hh with h₀|h₀ <;> simp [h₀]

theorem rho_le {s} (hs : C.regular s) (i) : (C.shift s hs).rho i ≤ C.rho i := by
  let L : (C.shift s hs).off i →ₗ[K] Pair K m :=
    (shear s).comp ((C.shift s hs).off i).subtype
  have hi : Function.Injective L := (shear_inj s).comp Subtype.val_injective
  have hh : LinearMap.range L ≤ C.off i := by
    rintro _ ⟨x,rfl⟩
    have he : (C.shift s hs).minor i * (C.shift s hs).join x.val = 0 :=
      mem_ker.mp x.property
    rw [C.shift_join,C.shift_vanish] at he
    exact mem_ker.mpr he
  have hf := finrank_mono hh
  rw [LinearMap.finrank_range_of_inj hi] at hf
  exact hf

def lift (i) (s : K) : C.off i →ₗ[K] Vec K r :=
  (LinearMap.mulLeft K (C.scale s)).comp (C.join.comp (C.off i).subtype)

theorem lift_apply (i s) (x : C.off i) : C.lift i s x = C.scale s * C.join x.val := rfl

theorem lift_inj (i) {s} (hs : C.regular s) : Function.Injective (C.lift i s) := by
  intro x y h
  apply Subtype.ext
  apply C.join_inj
  funext t
  exact mul_left_cancel₀ (hs t) (congrFun h t)

theorem lift_zero (i) {s} (hs : C.regular s) (x : C.off i) :
    (C.shift s hs).minor i * C.lift i s x = 0 :=
  (C.shift_vanish hs i _).mpr (mem_ker.mp x.property)

theorem lift_mem (i) {s} (hs : C.regular s) :
    LinearMap.range (C.lift i s) ≤ LinearMap.range (C.shift s hs).join := by
  rintro _ ⟨x,rfl⟩
  refine ⟨(x.val.1+s • x.val.2,x.val.2),?_⟩
  rw [shift_join,shear_apply,lift_apply]
  simp

theorem lift_read (i) {s} (hs : C.regular s) (x : C.off i) (j) :
    (C.shift s hs).readPower i j (C.lift i s x) = C.readPower i j (C.lift i s x) := by
  have he : (C.shift s hs).D i ^ j * C.lift i s x = C.D i ^ j * C.lift i s x := by
    funext t
    rw [Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,Pi.pow_apply]
    by_cases h : C.minor i t = 0
    · rw [C.shift_fixed hs i t h]
    · have h₀ : C.minor i t * C.join x.val t = 0 :=
        congrFun (mem_ker.mp x.property) t
      have hh := (mul_eq_zero.mp h₀).resolve_left h
      rw [lift_apply,Pi.mul_apply,hh,mul_zero,mul_zero,mul_zero]
  rw [readPower_apply,readPower_apply,he]
  rfl

theorem lifted (hδ : r = 6*m+δ) (i) {s} (hs : C.regular s) :
    ∃ V : Submodule K ↥(C.off i), C.rho i ≤ 3*finrank K V + 1801486*δ ∧
      ∀ x ∈ V, (C.shift s hs).Seen i (C.lift i s x) := by
  obtain ⟨U,hu,hd,h⟩ := (C.shift s hs).track_bound hδ i
  have hi := finrank_mono hu
  let a := finrank K (LinearMap.range (C.shift s hs).join)
  let c := finrank K U
  obtain ⟨V,hv,hV⟩ := OnLarge.into (C.lift i s) (C.lift_mem i hs) hu
    (show a ≤ c + (a-c) by omega)
  refine ⟨V,?_,fun x hx => h _ (hV x hx)⟩
  have hh := C.rho_le hs i
  change C.rho i ≤ finrank K V + (a-c) at hv
  unfold a c at hv
  omega

end MMField.Pencil
