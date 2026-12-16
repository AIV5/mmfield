module

public import MMField.Narrow

@[expose] public section

/-! The two blocks X and Y - E X span almost the entire decoder
kernel. The second coefficient is read off using an arbitrary row. -/

noncomputable section
namespace MMField.Narrow
open Module LinearMap Submodule
variable {K : Type*} [Field K] {d m r δ n : ℕ} (C : Narrow K d m r δ)

def T (i : Fin d) : Module.End K (Vec K m) :=
  C.R.comp ((LinearMap.mulLeft K (C.D i)).comp C.X)

def Good (x : Vec K m) := ∀ i, C.D i * C.X x = C.X (C.T i x)

theorem good_large : OnLarge K (d*(2*δ)) C.Good := by
  have he := OnLarge.many C.near
  rw [Fintype.card_fin] at he
  exact he

def read := C.π.comp C.W

def G := C.Y - (LinearMap.mulLeft K C.E).comp C.X
def diff (i : Fin d) := (LinearMap.mulLeft K (C.D i)).comp C.Y -
  (LinearMap.mulLeft K (C.B i)).comp C.X

theorem G_apply (x) : C.G x = C.Y x - C.E*C.X x := rfl
theorem diff_apply (i x) : C.diff i x = C.D i*C.Y x - C.B i*C.X x := rfl

theorem G_zero (x) : C.W (C.G x) = 0 := by rw [G_apply,map_sub,C.ex,sub_self]

theorem diff_zero (i) : LinearMap.range (C.diff i) ≤ ker C.W := by
  rintro _ ⟨x,rfl⟩
  rw [mem_ker,diff_apply,map_sub,C.bx,sub_self]

theorem G_read {x} (hx : C.Good x) (i y) :
    C.read (C.D i * (C.G x + C.X y)) = row (K:=K) i x := by
  rw [G_apply,mul_add,mul_sub,mul_left_comm (C.D i) C.E,hx i,read,comp_apply,
    map_add,map_sub,C.ex,C.dx,add_zero,map_sub,C.dy,C.py,sub_zero]

theorem fill (i : Fin d) :
    ∃ U ≤ ker C.W, finrank K (ker C.W) ≤ finrank K U + (δ+d*(2*δ)) ∧
      ∀ v ∈ U, ∃ x y, C.Good x ∧ v = C.G x + C.X y := by
  obtain ⟨H,hh,hH⟩ := C.good_large
  let L : (H × Vec K m) →ₗ[K] Vec K r := (C.G.comp H.subtype).coprod C.X
  have hl (z) : L z = C.G z.1.val + C.X z.2 := rfl
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [hl] at hz
    have hr := C.G_read (hH _ z.1.property) i z.2
    rw [hz,mul_zero,map_zero] at hr
    have h₀ : z.1.val = 0 := by simpa [row] using congrFun hr.symm i
    rw [h₀,map_zero,zero_add] at hz
    exact Prod.ext (Subtype.ext h₀) ((C.rx z.2).symm.trans ((congrArg C.R hz).trans (map_zero _)))
  refine ⟨LinearMap.range L,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    rw [mem_ker,hl,map_add,G_zero,C.wx,add_zero]
  · rw [C.dim,LinearMap.finrank_range_of_inj hi,finrank_prod]
    rw [show finrank K (Vec K m) = m by simp [Vec]] at hh ⊢
    omega
  · rintro _ ⟨z,rfl⟩
    exact ⟨_,_,hH _ z.1.property,hl z⟩

def Filled (x : Vec K m) := C.Good x ∧
  ∀ i, ∃ y z, C.Good y ∧ C.diff i x = C.G y + C.X z

def cost (d δ : ℕ) := d*(2*δ)+d*(δ+d*(2*δ))

theorem filled_large (hd : 4 ≤ d) : OnLarge K (cost d δ) C.Filled := by
  obtain ⟨U,hu,hU,h⟩ := C.fill ⟨0,by omega⟩
  have he := OnLarge.many fun i => OnLarge.into (C.diff i) (C.diff_zero i) hu hU
  rw [Fintype.card_fin] at he
  exact (C.good_large.inter he).mono fun _ hx => ⟨hx.1,fun i => h _ (hx.2 i)⟩

theorem diff_read {x} (hx : C.Good x) (i j) :
    C.read (C.D j * C.diff i x) - row (K:=K) j (C.T i x) =
    C.read (C.D i * C.diff j x) - row (K:=K) i (C.T j x) := by
  have he (a y) : C.read (C.B a * C.X y) = row (K:=K) a y := by
    rw [read,comp_apply,C.bx,C.dy]
  rw [diff_apply,diff_apply,mul_sub,mul_sub,mul_left_comm (C.D j) (C.B i),
    mul_left_comm (C.D i) (C.B j),hx i,hx j,map_sub,map_sub,he,he,mul_left_comm]
  abel

theorem diff_eq {x} (hd : 4 ≤ d) (hx : C.Filled x) (i) :
    ∃ z, C.diff i x = C.G (C.T i x) + C.X z := by
  obtain ⟨j,hj⟩ : ∃ j : Fin d, j ≠ i := by
    let a : Fin d := ⟨0,by omega⟩
    let b : Fin d := ⟨1,by omega⟩
    exact if ha : a = i then ⟨b,fun h => (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val (h.trans ha.symm))⟩ else ⟨a,ha⟩
  obtain ⟨u,v,hu,he⟩ := hx.2 i
  obtain ⟨w,z,hw,hf⟩ := hx.2 j
  have hh := C.diff_read hx.1 i j
  rw [he,hf,C.G_read hu,C.G_read hw] at hh
  have h : u = C.T i x := by simpa [row,hj,sub_eq_zero] using congrFun hh j
  exact ⟨v,h ▸ he⟩

end MMField.Narrow
