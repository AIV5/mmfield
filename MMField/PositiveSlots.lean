module

public import MMField.MakeChart

@[expose] public section

/-! Recovering the positive input slots by reading through a different
output row. This avoids changing the basis of the inner coordinates. -/

noncomputable section
namespace MMField.Chart
open Module LinearMap Submodule
variable {K : Type*} [Field K] {p q m r δ b : ℕ} [NeZero p] [NeZero q]
  (C : Chart K p q m r)

def pre (a : Fin p) := (C.op a (C.col 0)).comp (C.X (C.col 0))

theorem pre_eval (a x l) : C.W l (C.pre a x) = if l = a then x else 0 := by
  change C.W l (C.D a (C.col 0) * C.X (C.col 0) x) = _
  simp [C.eval]

def off (a : Fin p) (b j : Fin q) : Vec K m →ₗ[K] Vec K r :=
  (C.op a b).comp (C.X j) - if b = j then C.pre a else 0

theorem off_eq (a b j x) :
    C.off a b j x = C.D a b * C.X j x - if b = j then C.pre a x else 0 := by
  by_cases h : b = j <;> simp [h,off,op]

theorem off_null (a b j) : LinearMap.range (C.off a b j) ≤ C.null := by
  rintro _ ⟨x,rfl⟩
  apply mem_ker.mpr
  funext l
  change C.W l (C.off a b j x) = 0
  by_cases h : b = j <;> simp [off_eq,map_sub,pre_eval,C.eval,h]

theorem start_read {x : Vec K m} (hx : C.Start x) (i : Fin 3)
    {a : Fin p} (h : C.row i ≠ a) (b : Fin q) {j : Fin q} (hj : j ≠ 0) :
    C.read (C.row i) 0 (C.D a b * C.X j x) = 0 := by
  change C.W (C.row i) (C.D (C.row i) 0 * (C.D a b * C.X j x)) = _
  rw [mul_left_comm]
  exact C.annihilate h b (hx i j hj)

def Clean (x : Vec K m) : Prop :=
  ∀ a b j, j ≠ 0 → C.off a b j x ∈ LinearMap.range C.encode

theorem clean_large (hδ : r = (p+q)*m+δ) (hs : OnLarge K b C.Start) :
    OnLarge K (b + p*(q*q)*(δ+b)) C.Clean := by
  obtain ⟨o,ho,_⟩ := C.spare 0 0
  obtain ⟨U,hu,hU,hv⟩ := C.fill (P := C.pre 0) (fun x l => C.pre_eval 0 x l)
    hδ hs (C.row o) (fun _ hx => C.start_read hx o ho _ (C.col_ne 0))
  have he := OnLarge.many (ι := Fin p × Fin q × Fin q) (fun t =>
    OnLarge.into (C.off t.1 t.2.1 t.2.2) (C.off_null _ _ _) hu hU)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  refine (hs.inter he).mono ?_
  rintro x ⟨hx,hh⟩ a b j hj
  obtain ⟨y,hy,hy'⟩ := hv _ (hh (a,b,j))
  obtain ⟨i,hi,hpos⟩ := C.spare a 0
  have hr := C.adjust_first (C.pre 0) y (C.row i)
    (C.start_read hy' i hpos _ (C.col_ne 0))
  have h₀ : C.read (C.row i) 0 (C.off a b j x) = 0 := by
    have hpre : C.read (C.row i) 0 (C.pre a x) = 0 :=
      C.start_read hx i hi _ (C.col_ne 0)
    rw [off_eq,map_sub,C.start_read hx i hi b hj]
    split <;> simp [hpre]
  change C.adjust (C.pre 0) y = C.off a b j x at hy
  rw [hy,h₀] at hr
  refine ⟨y,?_⟩
  change C.encode y - C.pre 0 (y 0) = _ at hy
  rwa [← hr,map_zero,sub_zero] at hy

def T (a : Fin p) (b : Fin q) : Module.End K (Vec K m) :=
  (C.W (C.other a)).comp ((C.op a b).comp (C.pre (C.other a)))

def P (a : Fin p) := C.pre a - (C.X (C.col 0)).comp (C.T a (C.col 0))

theorem P_eval (a x l) : C.W l (C.P a x) = if l = a then x else 0 := by
  simp [P,pre_eval,C.base,C.col_ne]

theorem recover {x : Vec K m} (h : C.Clean x) (a b l) {j : Fin q} (hj : j ≠ 0) :
    C.read (C.other a) l (C.D a b * C.X j x) = if l = j then C.T a b x else 0 := by
  have h₀ := C.annihilate (C.other_ne a) b (h (C.other a) l j hj)
  rw [off_eq,mul_sub,map_sub] at h₀
  change C.W (C.other a) (C.D (C.other a) l * (C.D a b * C.X j x)) = _
  rw [mul_left_comm]
  apply (sub_eq_zero.mp h₀).trans
  split
  · rfl
  · rw [mul_zero,map_zero]

theorem slot_mem (j x) : C.X j x ∈ LinearMap.range C.encode := by
  refine ⟨Pi.single j x,?_⟩
  simp [encode,LinearMap.sum_apply,Pi.single_apply,apply_ite]

theorem eq_of_read (a : Fin p) {x y : Vec K r}
    (hx : x ∈ LinearMap.range C.encode) (hy : y ∈ LinearMap.range C.encode)
    (he : ∀ b, C.read a b x = C.read a b y) : x = y := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact congrArg C.encode (funext fun b => (C.read_encode a b x).symm.trans
    ((he b).trans (C.read_encode a b y)))

theorem read_slot (a b j x) : C.read a b (C.X j x) = if b = j then x else 0 := by
  change C.W a (C.D a b * C.X j x) = _
  simp [C.eval]

theorem positive {x : Vec K m} (h : C.Clean x) (a b) {j : Fin q} (hj : j ≠ 0) :
    C.D a b * C.X j x = C.X j (C.T a b x) + if b = j then C.P a x else 0 := by
  have hpre (l) : C.read (C.other a) l (C.pre a x) =
      if l = C.col 0 then C.T a (C.col 0) x else 0 := C.recover h _ _ l (C.col_ne 0)
  by_cases hb : b = j
  · have hh : C.off a b j x = C.X j (C.T a b x) -
        C.X (C.col 0) (C.T a (C.col 0) x) := by
      apply C.eq_of_read (C.other a) (h a b j hj) (Submodule.sub_mem _
        (C.slot_mem _ _) (C.slot_mem _ _))
      intro l
      rw [off_eq,ite_eq_left hb,map_sub,recover _ h _ _ _ hj,hpre,map_sub,read_slot,read_slot]
    rw [off_eq,ite_eq_left hb] at hh
    rw [ite_eq_left hb, P,LinearMap.sub_apply,comp_apply]
    exact sub_eq_iff_eq_add.mp hh |>.trans (by abel)
  · have hh := h a b j hj
    rw [off_eq,ite_eq_right hb,sub_zero] at hh
    rw [ite_eq_right hb,add_zero]
    apply C.eq_of_read (C.other a) hh (C.slot_mem _ _)
    intro l
    rw [recover _ h _ _ _ hj,read_slot]

end MMField.Chart
