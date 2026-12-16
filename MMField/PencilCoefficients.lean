module

public import MMField.PencilPeel

@[expose] public section

/-! Four consecutive comparisons recover the mixed actions and the
quadratic relation required in the last direction. -/

noncomputable section
namespace MMField.Pencil
open LinearMap Module Submodule
variable {K : Type*} [Field K] {d m r δ b n : ℕ} (C : Pencil K d m r)

theorem read_G {i : Fin d} {x t : Vec K m} (h : C.D i*C.X x = C.X t) (y) :
    C.W (C.D i * (C.G x + C.X y)) i.succ = x := by
  rw [G_apply,mul_add,mul_sub,mul_left_comm (C.D i) C.E,h,map_add,map_sub,C.dx,C.dy,C.ex]
  simp [row]

theorem fill (hδ : r = (d+1+2)*m+δ) (hb : δ ≤ b) (i : Fin d)
    (T : Module.End K (Vec K m)) (h : OnLarge K b (fun x => C.D i*C.X x = C.X (T x))) :
    ∃ V A : Module.End K (Vec K m), OnLarge K (2*b) (fun x => C.F x = C.G (V x) + C.X (A x)) := by
  let L := C.G.coprod C.X
  obtain ⟨H,hh,hH⟩ := h
  let f : H × Vec K m →ₗ[K] Vec K r := (C.G.comp H.subtype).coprod C.X
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change C.G x.1.val + C.X x.2 = 0 at hx
    have hr := C.read_G (hH _ x.1.property) x.2
    rw [hx,mul_zero,map_zero] at hr
    have he : x.1.val = 0 := hr.symm
    rw [he,map_zero,zero_add] at hx
    exact Prod.ext (Subtype.ext he) (C.inj (hx.trans (map_zero _).symm))
  have hl : LinearMap.range f ≤ LinearMap.range L := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(x.1.val,x.2),rfl⟩
  have hd : finrank K (ker C.W) ≤ finrank K (LinearMap.range L) + 2*b := by
    have hh' := finrank_mono hl
    rw [LinearMap.finrank_range_of_inj hi,finrank_prod] at hh'
    rw [show finrank K (Vec K m) = m by simp [Vec]] at hh hh'
    rw [C.kdim hδ]
    omega
  have hm : LinearMap.range L ≤ ker C.W := by
    rintro _ ⟨x,rfl⟩
    change C.G x.1 + C.X x.2 ∈ ker C.W
    rw [mem_ker,G_apply,map_add,map_sub,C.wy,C.ex,C.wx,sub_self,add_zero]
  have hf : LinearMap.range C.F ≤ ker C.W := by
    rintro _ ⟨x,rfl⟩
    exact mem_ker.mpr (C.ey x)
  obtain ⟨g,hg⟩ := partial_inverse L
  let P := g.comp C.F
  exact ⟨(LinearMap.fst K _ _).comp P,(LinearMap.snd K _ _).comp P,
    (OnLarge.into C.F hf hm hd).mono fun _ hx => (hg _ hx).symm⟩

structure Chain (C : Pencil K d m r) (b : ℕ) (i : Fin d) where
  T : Module.End K (Vec K m)
  U : Module.End K (Vec K m)
  L : Module.End K (Vec K m)
  R : Module.End K (Vec K m)
  S : Module.End K (Vec K m)
  h0 : OnLarge K b (fun x => C.D i*C.X x = C.X (T x))
  h1 : OnLarge K (2*b) (fun x => -C.Kmap i x + C.G (T x) = C.X (U x))
  h2 : OnLarge K (4*b) (fun x => C.B i*C.Y x = C.F (T x) + C.G (U x) + C.X (L x))
  h3 : OnLarge K (8*b) (fun x => C.F (U x) - C.G (L x) = C.X (R x))
  h4 : OnLarge K (16*b) (fun x => -C.F (L x) + C.G (R x) = C.X (S x))

theorem chain [Infinite K] (h : C.Thin b) (i) : Nonempty (C.Chain b i) := by
  obtain ⟨T,h₀,h⟩ := C.peel (C.start h i)
  obtain ⟨U,h₁,h⟩ := C.peel h
  obtain ⟨L,h₂,h⟩ := C.peel h
  obtain ⟨R,h₃,h⟩ := C.peel h
  obtain ⟨S,h₄,_⟩ := C.peel h
  refine ⟨⟨T,U,-L,R,S,h₀,h₁,?_,?_,?_⟩⟩
  · rw [show 4*b = 2*(2*b) by omega]
    refine h₂.mono ?_
    intro x hx
    change - (C.B i*C.Y x) + C.F (T x) + C.G (U x) = C.X (L x) at hx
    rw [LinearMap.neg_apply,map_neg,← hx]
    abel
  · rw [show 8*b=2*(2*(2*b)) by omega]
    refine h₃.mono ?_
    intro x hx
    simpa only [zero_add,LinearMap.add_apply,comp_apply,LinearMap.neg_apply,map_neg,
      sub_neg_eq_add] using hx
  · rw [show 16*b=2*(2*(2*(2*b))) by omega]
    refine h₄.mono ?_
    intro x hx
    simpa only [zero_add,LinearMap.add_apply,comp_apply,LinearMap.neg_apply,map_neg,
      neg_neg] using hx

theorem compare {i : Fin d} {x t y u z w : Vec K m} (h : C.D i*C.X x = C.X t)
    (h' : C.D i*C.X y = C.X u) (he : C.G x + C.X z = C.G y + C.X w) :
    x = y ∧ z = w := by
  have hh : x = y := by rw [← C.read_G h z,he,C.read_G h']
  exact ⟨hh,C.inj (add_left_cancel (by rw [hh] at he; exact he))⟩

end MMField.Pencil
