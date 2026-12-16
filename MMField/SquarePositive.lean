module

public import MMField.SquareStart

@[expose] public section

/-! Recover the positive columns simultaneously on the smaller space. -/

noncomputable section
namespace MMField.Chart
open Module LinearMap Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {m r δ b : ℕ} (C : Chart K 3 3 m r)

theorem cancel_many {ι : Type*} [Fintype ι] (hδ : r = 6*m + δ)
    (T : ι → V →ₗ[K] Vec K r) (ht : ∀ i, LinearMap.range (T i) ≤ C.null)
    {P : V → Prop} (hp : OnLarge K b P)
    (h : ∀ x, P x → ∀ i, ∀ l : Fin 2, C.W l.succ (C.D (Fin.succ (0:Fin 2)) 0 * T i x) = 0) :
    OnLarge K (b+Fintype.card ι * (6*δ))
      (fun x => P x ∧ ∀ i, T i x ∈ LinearMap.range C.tail) := by
  obtain ⟨U,hu,hU⟩ := hp
  have hc (i) : OnLarge K (6*δ) (fun x : U => T i x.val ∈ LinearMap.range C.tail) := by
    have hh : LinearMap.range ((T i).comp U.subtype) ≤ C.null :=
      (LinearMap.range_comp_le_range _ _).trans (ht i)
    have h₀ : OnLarge K 0 (fun x : U => P x.val) := OnLarge.all fun x => hU _ x.property
    have he := C.cancelB hδ 0 hh h₀ (fun x hx => h _ hx i)
    rw [zero_add] at he
    exact he.mono (fun _ hx => hx.2)
  obtain ⟨D,hd,hD⟩ := OnLarge.many hc
  refine ⟨D.map U.subtype,?_,?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    omega
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨hU _ x.property,hD x hx⟩

theorem scalar_off {x} (hx : C.ScalarAt x) (i : Fin 2) (a b) {j : Fin 3} (hj : j ≠ 0) :
    C.D i.succ 0 * C.off a b j x = C.off a b j (C.firstOp i x) := by
  have h : C.D i.succ 0 * C.pre a x = C.pre a (C.firstOp i x) := by
    change _ * (C.D _ _ * C.X (C.col 0) x) = _
    rw [mul_left_comm,(hx i).2 _ (C.col_ne 0)]
    rfl
  rw [off_eq,off_eq,mul_sub,mul_left_comm,(hx i).2 _ hj]
  split <;> simp only [h,mul_zero]

def SquareClean (x : Vec K m) := C.ScalarAt x ∧ C.Clean x

theorem square_clean (hδ : r = 6*m+δ) :
    OnLarge K (180*δ) (fun x : C.S => C.SquareClean x.val) := by
  let T (u : Fin 3 × Fin 3 × Fin 2) := (C.off u.1 u.2.1 u.2.2.succ).comp C.S.subtype
  have ht (u) : LinearMap.range (T u) ≤ C.null :=
    (LinearMap.range_comp_le_range _ _).trans (C.off_null _ _ _)
  have he := C.cancel_many hδ T ht (C.scalar_large hδ) (by
    intro x hx u l
    change C.W _ (_ * C.off _ _ _ x.val) = 0
    rw [C.scalar_off hx _ _ _ (Fin.succ_ne_zero _)]
    exact congrFun (mem_ker.mp (C.off_null _ _ _ (LinearMap.mem_range_self _ _))) l.succ)
  simp only [Fintype.card_prod,Fintype.card_fin] at he
  refine (he.relax (by omega : 72*δ+3*(3*2)*(6*δ) ≤ 180*δ)).mono ?_
  intro x hx
  refine ⟨hx.1,?_⟩
  intro a b j hj
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  obtain ⟨y,hy⟩ := hx.2 (a,b,j)
  exact hy ▸ C.tail_mem y

theorem tail_common (y) (h : ∀ i : Fin 2, C.D i.succ 0 * C.tail y ∈ LinearMap.range C.tail) :
    y ∈ C.normal.core.common := by
  apply mem_ker.mpr
  funext i
  let z : ker C.normal.W := ⟨_,mem_ker.mpr (C.normal.dx i y)⟩
  change (LinearMap.range C.normal.xMap).mkQ z = 0
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain ⟨u,hu⟩ := h i
  exact ⟨u,Subtype.ext hu⟩

theorem keeps_S {x} (h : C.SquareClean x) (h' : ∀ i, C.SquareClean (C.firstOp i x))
    (a b) : C.T a b x ∈ C.S := by
  obtain ⟨j,hj,hb⟩ := C.unused b
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  have hi : MMField.row (K:=K) j (C.T a b x) ∈ C.normal.core.common := by
    apply C.tail_common
    intro i
    refine ⟨MMField.row (K:=K) j (C.T a b (C.firstOp i x)),?_⟩
    have h₁ := C.positive h.2 a b hj
    have h₂ := C.positive (h' i).2 a b hj
    rw [ite_eq_right (Ne.symm hb),add_zero] at h₁ h₂
    rw [tail_row,tail_row,← h₁,← h₂,mul_left_comm (C.D i.succ 0),(h.1 i).2 j.succ hj]
  simpa [MMField.row] using Core.mem_square.mp (C.normal.core.common_wide hi) j

def StableReady (x : Vec K m) := C.Ready x ∧ ∀ a b, C.T a b x ∈ C.S

theorem retract : ∃ g : Vec K m →ₗ[K] C.S, ∀ y ∈ C.S, (g y).val = y := by
  obtain ⟨g,hg⟩ := C.S.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr Subtype.val_injective)
  exact ⟨g,fun y hy => congrArg Subtype.val (DFunLike.congr_fun hg ⟨y,hy⟩)⟩

theorem stable_ready (hδ : r = 6*m+δ) :
    OnLarge K (5400*δ) (fun x : C.S => C.StableReady x.val) := by
  obtain ⟨g,hg⟩ := C.retract
  have he := (C.square_clean hδ).close (fun i => g.comp ((C.firstOp i).comp C.S.subtype))
  rw [Fintype.card_fin] at he
  have hs : OnLarge K (540*δ) (fun x : C.S => C.Clean x.val ∧ ∀ a b, C.T a b x.val ∈ C.S) := by
    refine (he.relax (by omega : 180*δ+2*(180*δ) ≤ 540*δ)).mono ?_
    intro x hx
    refine ⟨hx.1.2,C.keeps_S hx.1 ?_⟩
    intro i
    have hh : C.SquareClean (g (C.firstOp i x.val)).val := hx.2 i
    rwa [hg _ (hx.1.1 i).1] at hh
  have hr := hs.close (fun u : Fin 3 × Fin 3 => g.comp ((C.T u.1 u.2).comp C.S.subtype))
  rw [Fintype.card_prod,Fintype.card_fin] at hr
  refine (hr.relax (by omega : 540*δ+3*3*(540*δ) ≤ 5400*δ)).mono ?_
  intro x hx
  refine ⟨⟨hx.1.1,?_⟩,hx.1.2⟩
  intro a b
  have hh : C.Clean (g (C.T a b x.val)).val := (hx.2 (a,b)).1
  rwa [hg _ (hx.1.2 a b)] at hh

end MMField.Chart
