module

public import MMField.PencilCoefficients

@[expose] public section

/-! Recover V, A and the two families of endomorphisms from the
quadratic comparisons. Each bound here concerns one direction. -/

noncomputable section
namespace MMField.Pencil
open LinearMap Module Submodule
variable {K : Type*} [Field K] {d m r δ b n : ℕ} (C : Pencil K d m r)

structure Frame (C : Pencil K d m r) (b : ℕ) where
  rows : 3 ≤ d
  J : ∀ i, C.Chain b i
  V : Module.End K (Vec K m)
  A : Module.End K (Vec K m)
  split : OnLarge K (2*b) (fun x => C.F x = C.G (V x) + C.X (A x))

theorem frame [Infinite K] (hd : 3 ≤ d) (hδ : r = (d+1+2)*m+δ)
    (hb : δ ≤ b) (h : C.Thin b) : Nonempty (C.Frame b) := by
  let J := fun i => Classical.choice (C.chain h i)
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨V,A,hf⟩ := C.fill hδ hb i (J i).T (J i).h0
  exact ⟨⟨hd,J,V,A,hf⟩⟩

def Z := C.Y + (LinearMap.mulLeft K C.E).comp C.X
theorem Z_apply (x) : C.Z x = C.Y x + C.E*C.X x := rfl

namespace Frame
variable {C} (f : C.Frame b)

abbrev T (i) := (f.J i).T
abbrev U (i) := (f.J i).U

def P (i) := (LinearMap.mulLeft K (C.D i)).comp C.Y - C.Y.comp (f.T i)
def Q := (LinearMap.mulLeft K C.E).comp C.X - C.X.comp f.V
def H := C.Y + C.X.comp f.V

theorem P_apply (i x) : f.P i x = C.D i*C.Y x - C.Y (f.T i x) := rfl
theorem Q_apply (x) : f.Q x = C.E*C.X x - C.X (f.V x) := rfl
theorem H_apply (x) : f.H x = C.Y x + C.X (f.V x) := rfl
theorem H_eq (x) : f.H x = C.Z x - f.Q x := by rw [H_apply,Z_apply,Q_apply]; abel

theorem P_read (i x) (j : Fin d) : C.W (f.P i x) j.succ = if j = i then x else 0 := by
  rw [P_apply,map_sub,C.dy,C.wy]
  simp [row,Pi.single_apply,eq_comm]

theorem Q_read (x) : C.W (f.Q x) = row (K:=K) 0 x := by
  rw [Q_apply,map_sub,C.ex,C.wx,sub_zero]

theorem Q_inj : Function.Injective f.Q := by
  intro x y he
  simpa [f.Q_read,row] using congrArg (fun z => C.W z 0) he

theorem coeff (i) :
    OnLarge K (12*b) (fun x => (f.J i).L x = f.V (f.U i x) ∧ (f.J i).R x = f.A (f.U i x)) := by
  let J := f.J i
  have hh := (J.h3.inter (f.split.pull J.U)).inter
    ((J.h0.pull J.L).inter (J.h0.pull (f.V.comp J.U)))
  rw [show 12*b=8*b+2*b+(b+b) by omega]
  refine hh.mono ?_
  intro x hx
  refine C.compare hx.2.1 hx.2.2 ?_
  rw [← hx.1.2]
  exact (sub_eq_iff_eq_add'.mp hx.1.1).symm

theorem quadratic (i) :
    OnLarge K (32*b) (fun x => f.A (f.U i x) = f.V (f.V (f.U i x))) := by
  let J := f.J i
  have hh := ((J.h4.inter (f.split.pull J.L)).inter
    ((J.h0.pull J.R).inter (J.h0.pull (f.V.comp J.L)))).inter (f.coeff i)
  rw [show 32*b=(16*b+2*b+(b+b))+12*b by omega]
  refine hh.mono ?_
  intro x hx
  have he : C.G (J.R x) + C.X (-J.S x) = C.G (f.V (J.L x)) + C.X (f.A (J.L x)) := by
    rw [← hx.1.1.2,map_neg,← hx.1.1.1]
    abel
  have hu := (C.compare hx.1.2.1 hx.1.2.2 he).1
  exact hx.2.2.symm.trans (hu.trans (congrArg f.V hx.2.1))

theorem actionX (i) :
    OnLarge K (3*b) (fun x => C.minor i * C.X x = f.P i x + C.X (f.U i x)) := by
  rw [show 3*b=b+2*b by omega]
  refine ((f.J i).h0.inter (f.J i).h1).mono ?_
  intro x hx
  rw [minor,sub_mul,mul_assoc,hx.1,P_apply,← hx.2,Kmap_apply,G_apply]
  unfold T
  abel

theorem actionZ (i) : OnLarge K (19*b) (fun x => C.minor i * C.Z x = f.H (f.U i x)) := by
  rw [show 19*b=3*b+(4*b+12*b) by omega]
  refine ((f.actionX i).inter (((f.J i).h2).inter (f.coeff i))).mono ?_
  intro x hx
  rw [Z_apply,mul_add,mul_left_comm (C.minor i) C.E,hx.1]
  rw [minor,sub_mul,mul_assoc,hx.2.1,hx.2.2.1,F_apply,G_apply,mul_add,
    P_apply,mul_sub,H_apply]
  unfold T U
  abel

end Frame
end MMField.Pencil
