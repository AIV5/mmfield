module

public import MMField.RankPencil

@[expose] public section

/-! Compare successive coefficients of a quadratic family. Subtract a
constant lift and divide the remaining difference by the parameter.
At each step at most twice the previous codimension is lost. -/

noncomputable section
namespace MMField.Pencil
open LinearMap Module Submodule Filter
variable {K : Type*} [Field K] {d m r δ b n : ℕ} (C : Pencil K d m r)

def G := C.Y - (LinearMap.mulLeft K C.E).comp C.X
def F := (LinearMap.mulLeft K C.E).comp C.Y
def Kmap (i) := (LinearMap.mulLeft K (C.D i)).comp C.Y -
  (LinearMap.mulLeft K (C.B i)).comp C.X

theorem G_apply (x) : C.G x = C.Y x - C.E*C.X x := rfl
theorem F_apply (x) : C.F x = C.E*C.Y x := rfl
theorem Kmap_apply (i x) : C.Kmap i x = C.D i*C.Y x - C.B i*C.X x := rfl

theorem block_expand (s x) :
    C.block s x = C.X x - s • C.G x - s • (s • C.F x) := by
  rw [block_apply,scale,C.expand,one_mul,one_mul,G_apply,F_apply]

theorem block_spec (x t) : Jets.Spec (fun s => C.block s x t) (C.X x t) := by
  have he := ((Jets.Spec.const (C.X x t)).sub
    (Jets.Spec.param.mul (Jets.Spec.const (C.G x t)))).sub
    (Jets.Spec.param.mul (Jets.Spec.param.mul (Jets.Spec.const (C.F x t))))
  simpa only [block_expand,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zero_mul,sub_zero] using he

def Near (b : ℕ) (A B D : Vec K m →ₗ[K] Vec K r) :=
  ∀ᶠ s in cofinite, OnLarge K b
    (fun x => A x + s • B x + s • (s • D x) ∈ LinearMap.range (C.block s))

theorem peel [Infinite K] {A B D} (h : C.Near b A B D) :
    ∃ T : Module.End K (Vec K m), OnLarge K b (fun x => A x = C.X (T x)) ∧
      C.Near (2*b) (B + C.G.comp T) (D + C.F.comp T) 0 := by
  let L (s : K) := A + s • B + s • (s • D)
  have he : OnLarge K b (fun x => A x ∈ LinearMap.range C.X) := by
    refine OnLarge.specialize C.block L C.X A C.inj C.block_spec ?_ h
    intro x t
    have hh := ((Jets.Spec.const (A x t)).add
      (Jets.Spec.param.mul (Jets.Spec.const (B x t)))).add
      (Jets.Spec.param.mul (Jets.Spec.param.mul (Jets.Spec.const (D x t))))
    simpa only [L,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,zero_mul,add_zero] using hh
  obtain ⟨g,hg⟩ := partial_inverse C.X
  let T := g.comp A
  have ht : OnLarge K b (fun x => A x = C.X (T x)) := he.mono fun _ hx => (hg _ hx).symm
  refine ⟨T,ht,?_⟩
  filter_upwards [h,eventually_cofinite_ne 0] with s hs h₀
  rw [two_mul]
  refine (hs.inter ht).mono ?_
  intro x hx
  have hh := Submodule.sub_mem (LinearMap.range (C.block s)) hx.1
    (LinearMap.mem_range_self _ (T x))
  rw [C.block_expand s (T x),hx.2] at hh
  simp only [LinearMap.add_apply,comp_apply,LinearMap.zero_apply,smul_zero,add_zero]
  have hi := Submodule.smul_mem (LinearMap.range (C.block s)) s⁻¹ hh
  rw [show C.X (T x) + s • B x + s • (s • D x) -
      (C.X (T x) - s • C.G (T x) - s • (s • C.F (T x))) =
      s • (B x + C.G (T x) + s • (D x + C.F (T x))) by
        simp only [smul_add]; abel,inv_smul_smul₀ h₀] at hi
  exact hi

def Thin (b : ℕ) := ∀ᶠ s in cofinite, ∀ i, OnLarge K b
  (fun x => C.side s i x ∈ LinearMap.range (C.block s))

theorem thin_of_shift (h : ∀ s (hs : C.regular s), (C.shift s hs).Small b) : C.Thin b := by
  filter_upwards [C.regular_cofinite] with s hs
  intro i
  refine (h s hs i).mono ?_
  intro x hx
  change _ / C.scale s * C.block s x ∈ LinearMap.range (C.block s) at hx
  rw [block_apply,C.cancel hs] at hx
  exact hx

theorem start (h : C.Thin b) (i) :
    C.Near b ((LinearMap.mulLeft K (C.D i)).comp C.X) (-C.Kmap i)
      (-((LinearMap.mulLeft K (C.B i)).comp C.Y)) := by
  filter_upwards [h] with s hs
  refine (hs i).mono ?_
  intro x hx
  rw [side_apply,num,C.expand] at hx
  simp only [LinearMap.neg_apply,comp_apply,LinearMap.mulLeft_apply,Kmap_apply,smul_neg,
    ← sub_eq_add_neg]
  exact hx

end MMField.Pencil
