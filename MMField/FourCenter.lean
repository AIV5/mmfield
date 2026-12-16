module

public import MMField.FourCorrection

@[expose] public section

/-! A second use of the small relation space. When the errors belong
to the full image of X, their parameters are forced into the common
kernel after another controlled loss. -/

noncomputable section
namespace MMField.Four
open Module LinearMap Submodule
variable {K : Type*} [Field K] {m r δ n : ℕ} (C : Four K m r δ)
variable (v : C.U →ₗ[K] Input K m)

def Clear (x : C.U) := C.Good x ∧ ∀ i, C.error v i x ∈ LinearMap.range C.N.X

theorem error_symm {x} (hx : C.Good x) (i j) :
    C.N.D i * C.error v j x - C.N.D j * C.error v i x =
      C.error v j (C.T i x) - C.error v i (C.T j x) := by
  simp only [error_apply,P_apply,mul_sub]
  rw [mul_left_comm (C.N.D i) (C.N.D j),mul_left_comm (C.N.D i) (C.minor j),
    mul_left_comm (C.N.D j) (C.minor i),hx i,hx j,C.T_comm j i]
  abel

theorem error_cross (f : Vec K r →ₗ[K] Input K m)
    (hf : ∀ y ∈ LinearMap.range C.N.X, C.N.X (f y) = y)
    {x} (hx : C.Clear v x) (ht : ∀ i, C.Clear v (C.T i x)) (i j) :
    C.N.core.F i (f (C.error v j x)) = C.N.core.F j (f (C.error v i x)) := by
  let z (a b) : ker C.N.W := ⟨_,mem_ker.mpr (C.N.dx a (f (C.error v b x)))⟩
  have he : z i j - z j i ∈ LinearMap.range C.N.xMap := by
    obtain ⟨u,hu⟩ := (ht i).2 j
    obtain ⟨w,hw⟩ := (ht j).2 i
    refine ⟨u-w,Subtype.ext ?_⟩
    change C.N.X (u-w) = C.N.D i * C.N.X (f (C.error v j x)) -
      C.N.D j * C.N.X (f (C.error v i x))
    rw [map_sub,hu,hw,hf _ (hx.2 j),hf _ (hx.2 i),C.error_symm v hx.1]
  change (LinearMap.range C.N.xMap).mkQ (z i j) = (LinearMap.range C.N.xMap).mkQ (z j i)
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact he

def Exact (x : C.U) := C.Good x ∧ ∀ i, C.error v i x ∈ LinearMap.range C.X

theorem exact_large (h : OnLarge K (510*δ) (C.Clear v)) :
    OnLarge K (6174*δ) (C.Exact v) := by
  obtain ⟨f,hf⟩ := partial_inverse C.N.X
  have he := h.close C.T
  rw [Fintype.card_fin] at he
  have hi (j) : OnLarge K (2058*δ)
      (fun x => C.Good x ∧ C.error v j x ∈ LinearMap.range C.X) := by
    obtain ⟨i,hij⟩ := exists_ne j
    have hu := C.N.core.uncross C.dim hij (f.comp (C.error v j)) (f.comp (C.error v i))
      he (fun x hx => C.error_cross v f hf hx.1 hx.2 i j)
    rw [show 510*δ+3*(510*δ)+18*δ=2058*δ by omega] at hu
    exact hu.mono fun _ hx => ⟨hx.1.1.1,⟨⟨_,hx.2⟩,hf _ (hx.1.1.2 j)⟩⟩
  have hh := OnLarge.many hi
  rw [Fintype.card_fin,show 3*(2058*δ) = 6174*δ by omega] at hh
  exact hh.mono fun _ hx => ⟨(hx 0).1,fun j => (hx j).2⟩

theorem centered :
    ∃ v : C.U →ₗ[K] Input K m, (∀ x, C.R (C.second v x) = 0) ∧
      OnLarge K (6174*δ) (C.Exact v) := by
  obtain ⟨v,hv,he⟩ := C.choose_corrector
  exact ⟨v,hv,C.exact_large v (he.mono fun _ hx => ⟨hx.1,fun i => C.error_mem v hx.1 i (hx.2 i)⟩)⟩

def coeff (j) := C.R.comp ((LinearMap.mulLeft K (C.minor j)).comp C.X)

theorem P_center (hv : ∀ x, C.R (C.second v x) = 0) {x} (hx : C.Exact v x) (j) :
    C.P v j x = C.minor j * C.X x - C.X (C.coeff j x) := by
  obtain ⟨y,hy⟩ := hx.2 j
  have hr : C.R (C.P v j x) = 0 := by
    rw [P_apply,map_sub,C.pivot,hv,show (0:C.U).val = 0 from rfl,map_zero,mul_zero,
      map_zero,hv,sub_zero]
  rw [error_apply] at hy
  have hh := congrArg C.R hy
  rw [show C.R (C.X y) = y from C.rx y,map_sub,hr,zero_sub] at hh
  change y = - C.coeff j x at hh
  rw [hh,map_neg] at hy
  rw [sub_eq_iff_eq_add.mp hy.symm]
  abel

theorem P_action (hv : ∀ x, C.R (C.second v x) = 0) {x} (hx : C.Exact v x) (i)
    (ht : C.Exact v (C.T i x)) (j) (hu : C.Good (C.coeff j x)) :
    C.N.D i * C.P v j x = C.P v j (C.T i x) := by
  rw [C.P_center v hv hx,C.P_center v hv ht,mul_sub,hu i]
  have he : C.T i (C.coeff j x) = C.coeff j (C.T i x) := by
    have hh : C.T i (C.coeff j x) = C.R (C.N.D i * (C.minor j * C.X x)) :=
      (C.pivot _ _).symm
    rw [hh,mul_left_comm,hx.1 i]
    rfl
  rw [he,mul_left_comm,hx.1 i]

end MMField.Four
