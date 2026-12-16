module

public import MMField.MinorMotion

@[expose] public section

/-! Twenty-four iterates on both input slots. The observations of
the first twenty-four powers determine the vector on the stationary
part of the input. -/

noncomputable section
namespace MMField.Pencil
open LinearMap Module Submodule
variable {K : Type*} [Field K] {r m δ : ℕ} (C : Pencil K 3 m r)

def Seen (i) (v : Vec K r) :=
  (∀ j : ℕ, j < 24 → C.X (C.readPower i (j+1) v) =
    (j+1) • (C.D i ^ j * C.X (C.readPower i 1 v))) ∧
  (C.minor i*v = 0 → C.minor i*C.X (C.readPower i 1 v) = 0 → v = 0)

namespace Motion
variable {C} {i : Fin 3} (M : C.Motion δ i)

theorem tracked_inj {x} (hx : M.Track 24 x) (h : C.minor i * C.fixedX x = 0) : x = 0 := by
  have he := (hx 0 (by decide)).1
  rw [pow_zero,Module.End.one_apply] at he
  have hh : x.val 0 = 0 := C.active i he h
  apply Subtype.ext
  funext k
  rw [show k=0 by omega]
  exact hh

theorem seen {x y} (hx : M.Track 24 x) (hy : M.Track 24 y) :
    C.Seen i (M.Y x + C.fixedX y) := by
  have h₀ : C.readPower i 1 (M.Y x + C.fixedX y) = x.val 0 := by
    simpa using M.output hx hy 0 (by decide)
  constructor
  · intro j hj
    rw [M.output hx hy j hj,h₀,map_nsmul]
    exact congrArg ((j+1) • ·) (M.iterX hx j (by omega)).symm
  · intro hv hz
    rw [h₀] at hz
    have he := M.tracked_inj hx hz
    rw [he,map_zero,zero_add] at hv ⊢
    rw [M.tracked_inj hy hv,map_zero]

include M in
theorem span_bound :
    ∃ V ≤ LinearMap.range C.join, 2*finrank K C.N ≤ finrank K V + 600480*δ ∧
      ∀ v ∈ V, C.Seen i v := by
  obtain ⟨H,hd,hh⟩ := M.track 24
  let L : H × H →ₗ[K] Vec K r :=
    (M.Y.comp H.subtype).coprod (C.fixedX.comp H.subtype)
  have hl (z) : L z = M.Y z.1.val + C.fixedX z.2.val := rfl
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hw := M.output (hh _ z.1.property) (hh _ z.2.property) 0 (by decide)
    rw [hl] at hz
    rw [hz,map_zero] at hw
    have h₀ : z.1.val.val 0 = 0 := by simpa using hw.symm
    have hx : z.1.val = 0 := by
      apply Subtype.ext
      funext a
      rw [show a=0 by omega]
      exact h₀
    rw [hx,map_zero,zero_add] at hz
    exact Prod.ext (Subtype.ext hx) (Subtype.ext (C.fixedX_inj (hz.trans (map_zero _).symm)))
  refine ⟨LinearMap.range L,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨w,hw⟩ := M.shape z.1.val
    refine ⟨(z.1.val.val 0,z.2.val.val 0-w),?_⟩
    rw [hl,hw,fixedX_apply,join_apply]
    dsimp only
    rw [map_sub]
    abel
  · have hdim (A : Type _) [AddCommGroup A] [Module K A] [FiniteDimensional K A] :
        finrank K (A × A) = finrank K A + finrank K A := finrank_prod
    rw [LinearMap.finrank_range_of_inj hi,hdim H]
    omega
  · rintro _ ⟨z,rfl⟩
    exact M.seen (hh _ z.1.property) (hh _ z.2.property)

end Motion

theorem track_bound (hδ : r = 6*m+δ) (i) :
    ∃ V ≤ LinearMap.range C.join,
      3*finrank K (LinearMap.range C.join) ≤ 3*finrank K V + 2*C.rho i + 1801486*δ ∧
      ∀ v ∈ V, C.Seen i v := by
  obtain ⟨M⟩ := C.motion hδ i
  obtain ⟨V,hv,hd,h⟩ := M.span_bound
  refine ⟨V,hv,?_,h⟩
  rw [LinearMap.finrank_range_of_inj C.join_inj,finrank_prod,
    show finrank K (Vec K m) = m by simp [Vec]]
  have ha := C.initial_bound hδ i
  omega

end MMField.Pencil
