module

public import MMField.PositiveSlots

@[expose] public section

/-! Commuting the operators on the output lifts. A third output row
detects the commutator on the parameter space. One further application
of the decoder handles the missing input slot. -/

noncomputable section
namespace MMField.Chart
open Module LinearMap Submodule
variable {K : Type*} [Field K] {p q m r δ b : ℕ} [NeZero p] [NeZero q]
  (C : Chart K p q m r)

def Ready (x : Vec K m) := C.Clean x ∧ ∀ a b, C.Clean (C.T a b x)

theorem ready_large (h : OnLarge K b C.Clean) :
    OnLarge K (b + (p*q)*b) C.Ready := by
  have hh := h.close (fun i : Fin p × Fin q => C.T i.1 i.2)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  exact hh.mono fun _ hx => ⟨hx.1,fun a b => hx.2 (a,b)⟩

theorem action_aux {x : Vec K m} (h : C.Clean x) (a b c) {j : Fin q}
    (hj : j ≠ 0) (hb : b ≠ j) :
    C.D a b * C.P c x =
      C.D c j * C.X j (C.T a b x) - C.D a b * C.X j (C.T c j x) := by
  have hh := C.positive h c j hj
  have he : C.P c x = C.D c j * C.X j x - C.X j (C.T c j x) := by rw [hh]; simp
  rw [he,mul_sub,mul_left_comm,C.positive h _ _ hj,ite_eq_right hb,add_zero]

theorem P_read {x : Vec K m} (h : C.Clean x) (a b c l) :
    C.W l (C.D a b * C.P c x) = if l = c then C.T a b x else 0 := by
  obtain ⟨j,hj,hb⟩ := C.unused b
  rw [C.action_aux h a b c hj (Ne.symm hb),map_sub]
  simp [C.eval,Ne.symm hb]

theorem action_aux' {x : Vec K m} (h : C.Ready x) (a b c) {j : Fin q}
    (hj : j ≠ 0) (hb : b ≠ j) :
    C.D a b * C.P c x = C.P c (C.T a b x) +
      (C.X j (C.T c j (C.T a b x)) - C.X j (C.T a b (C.T c j x))) := by
  rw [C.action_aux h.1 a b c hj hb, C.positive (h.2 a b) _ _ hj,
    C.positive (h.2 c j) _ _ hj,ite_eq_right hb,add_zero,ite_eq_left (rfl : j = j)]
  abel

theorem read_twice {x : Vec K m} (h : C.Ready x) (a b c f l) (hl : l ≠ a) :
    C.W l (C.D a b * (C.D c f * C.P l x)) = C.T a b (C.T c f x) := by
  obtain ⟨j,hj,hf⟩ := C.unused f
  rw [C.action_aux' h c f l hj (Ne.symm hf),mul_add,mul_sub,map_add,map_sub,
    C.P_read (h.2 c f)]
  simp [C.eval,hl]

theorem T_comm {x : Vec K m} (h : C.Ready x) (a b c f) :
    C.T a b (C.T c f x) = C.T c f (C.T a b x) := by
  obtain ⟨i,hi,hi'⟩ := C.spare a c
  rw [← C.read_twice h _ _ _ _ _ hi,mul_left_comm,C.read_twice h _ _ _ _ _ hi']

theorem P_action {x : Vec K m} (h : C.Ready x) (a b c) :
    C.D a b * C.P c x = C.P c (C.T a b x) := by
  obtain ⟨j,hj,hb⟩ := C.unused b
  rw [C.action_aux' h a b c hj (Ne.symm hb),C.T_comm h,sub_self,add_zero]

def R (a : Fin p) (b : Fin q) : Vec K m →ₗ[K] Vec K r :=
  (C.op a b).comp (C.X 0) - (C.X 0 - C.P 0).comp (C.T a b) -
    if b = 0 then C.P a else 0

theorem R_apply (a b x) :
    C.R a b x = C.D a b * C.X 0 x - (C.X 0 (C.T a b x) - C.P 0 (C.T a b x)) -
      if b = 0 then C.P a x else 0 := by
  by_cases hb : b = 0 <;> simp [R,op,hb]

theorem R_null (a b) : LinearMap.range (C.R a b) ≤ C.null := by
  rintro _ ⟨x,rfl⟩
  apply mem_ker.mpr
  funext l
  change C.W l (C.R a b x) = 0
  by_cases hb : b = 0 <;> simp [R_apply,C.eval,C.base,C.P_eval,hb]

theorem R_read {x : Vec K m} (h : C.Ready x) (a b c f l) :
    C.W l (C.D c f * C.R a b x) =
    C.W l (C.D c f * (C.D a b * C.X 0 x)) -
      ((if l = c ∧ f = 0 then C.T a b x else 0) -
        if l = 0 then C.T c f (C.T a b x) else 0) -
      if l = a ∧ b = 0 then C.T c f x else 0 := by
  rw [R_apply,mul_sub,mul_sub,mul_sub,map_sub,map_sub,map_sub,C.eval,C.P_read (h.2 a b)]
  by_cases hb : b = 0 <;> simp [hb,C.P_read h.1]

theorem R_symm {x : Vec K m} (h : C.Ready x) (a b c f l) :
    C.W l (C.D c f * C.R a b x) = C.W l (C.D a b * C.R c f x) := by
  rw [C.R_read h,C.R_read h,mul_left_comm (C.D c f),C.T_comm h c f a b]
  abel

def Complete (x : Vec K m) := C.Ready x ∧ ∀ a b, C.R a b x = 0

theorem complete_large (hδ : r = (p+q)*m+δ) (hs : OnLarge K b C.Clean) :
    OnLarge K ((b+(p*q)*b) + p*q*(δ+b)) C.Complete := by
  obtain ⟨o,ho,_⟩ := C.spare 0 0
  have h₀ (i : Fin 3) (hp : C.row i ≠ 0) (x) (hx : C.Clean x) : C.read (C.row i) 0 (C.P 0 x) = 0 := by
    change C.W (C.row i) (C.D (C.row i) 0 * C.P 0 x) = 0
    rw [C.P_read hx,ite_eq_right hp]
  obtain ⟨U,hu,hU,hv⟩ := C.fill (P := C.P 0) (fun x l => C.P_eval 0 x l)
    hδ hs (C.row o) (h₀ o ho)
  have he := OnLarge.many (ι := Fin p × Fin q) (fun a =>
    OnLarge.into (C.R a.1 a.2) (C.R_null _ _) hu hU)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  refine ((C.ready_large hs).inter he).mono ?_
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,?_⟩
  intro a b
  obtain ⟨i,hi,hpos⟩ := C.spare a 0
  have hr (f) : C.read (C.row i) f (C.R a b x) = 0 := by
    change C.W (C.row i) (C.D (C.row i) f * C.R a b x) = _
    rw [C.R_symm hx]
    obtain ⟨y,hy,hy'⟩ := hv _ (hx' (C.row i,f))
    change C.adjust (C.P 0) y = C.R (C.row i) f x at hy
    rw [← hy]
    change C.W (C.row i) (C.D a b * (C.encode y - C.P 0 (y 0))) = 0
    rw [mul_sub,map_sub,C.annihilate hi b (LinearMap.mem_range_self _ _),
      C.P_read hy',ite_eq_right hpos,sub_zero]
  obtain ⟨y,hy,hy'⟩ := hv _ (hx' (a,b))
  change C.adjust (C.P 0) y = C.R a b x at hy
  have hz := C.adjust_first (C.P 0) y (C.row i) (h₀ i hpos _ hy')
  rw [hy,hr] at hz
  change C.encode y - C.P 0 (y 0) = _ at hy
  rw [← hz,map_zero,sub_zero] at hy
  have hy₀ : y = 0 := by
    funext j
    rw [← C.read_encode (C.row i) j y,hy,hr]
    rfl
  rw [← hy,hy₀,map_zero]

end MMField.Chart
