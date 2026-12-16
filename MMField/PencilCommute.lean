module

public import MMField.PencilFrame

@[expose] public section

/-! Read the equality Dⱼ Cᵢ Q = Cᵢ Dⱼ Q twice. Row j distinct
from i kills the commutator with V. Row zero then controls the
commutator with Uᵢ for every j. -/

noncomputable section
namespace MMField.Pencil.Frame
open LinearMap Module Submodule
variable {K : Type*} [Field K] {d m r δ b n : ℕ} {C : Pencil K d m r} (f : C.Frame b)

def comm (i) := (f.T i).comp f.V - f.V.comp (f.T i)
def rest (i) := (f.T i).comp f.A - f.A.comp (f.T i) +
  f.V.comp (f.U i) - (f.U i).comp f.V

theorem comm_apply (i x) : f.comm i x = f.T i (f.V x) - f.V (f.T i x) := rfl
theorem rest_apply (i x) : f.rest i x = f.T i (f.A x) - f.A (f.T i x) +
    f.V (f.U i x) - f.U i (f.V x) := rfl

theorem actD (i) : OnLarge K b (fun x => C.D i*C.X x = C.X (f.T i x)) := (f.J i).h0

theorem DQ₀ (i) : OnLarge K (2*b) (fun x =>
    C.D i*f.Q x = f.Q (f.T i x) - C.X (f.comm i x)) := by
  rw [two_mul]
  refine ((f.actD i).inter ((f.actD i).pull f.V)).mono ?_
  intro x hx
  rw [Q_apply,mul_sub,mul_left_comm,hx.1,hx.2,Q_apply,comm_apply,map_sub]
  abel

theorem DG (i) : OnLarge K b (fun x =>
    C.D i*C.G x = C.G (f.T i x) + f.P i x) := by
  refine (f.actD i).mono ?_
  intro x hx
  rw [G_apply,mul_sub,mul_left_comm,hx,G_apply,P_apply]
  abel

theorem EP₀ (i) : OnLarge K (6*b) (fun x =>
    C.E*f.P i x = f.P i (f.V x) + C.G (f.comm i x) + C.X (f.T i (f.A x) - f.A (f.T i x))) := by
  rw [show 6*b=2*b+2*b+(b+b) by omega]
  refine ((f.split.inter (f.split.pull (f.T i))).inter
    (((f.DG i).pull f.V).inter ((f.actD i).pull f.A))).mono ?_
  intro x hx
  rw [P_apply,mul_sub,mul_left_comm C.E,← F_apply,← F_apply,hx.1.1,hx.1.2,mul_add,
    hx.2.1,hx.2.2,comm_apply,map_sub,map_sub]
  abel

theorem CQ₀ (i) : OnLarge K (12*b) (fun x =>
    C.minor i*f.Q x = f.Q (f.U i x) + C.G (f.comm i x) + C.X (f.rest i x)) := by
  rw [show 12*b=6*b+(3*b+3*b) by omega]
  refine ((f.EP₀ i).inter ((f.actionX i).inter ((f.actionX i).pull f.V))).mono ?_
  intro x hx
  rw [Q_apply,mul_sub,mul_left_comm,hx.2.1,hx.2.2,mul_add,hx.1,Q_apply,rest_apply,
    map_sub,map_sub,map_add,map_sub]
  abel

theorem read_CQ {i : Fin d} (j : Fin d) (x)
    (hx : C.minor i*f.Q x = f.Q (f.U i x) + C.G (f.comm i x) + C.X (f.rest i x)) :
    C.W (C.minor i*f.Q x) j.succ = 0 := by
  rw [hx,G_apply]
  simp [map_add,map_sub,f.Q_read,C.ex,C.wx,C.wy,row]

include f in
theorem spare (i : Fin d) : ∃ j, j ≠ i := by
  have hd := f.rows
  let a : Fin d := ⟨0,by omega⟩
  let d' : Fin d := ⟨1,by omega⟩
  exact if h : a = i then ⟨d',fun e => (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val (e.trans h.symm))⟩
    else ⟨a,h⟩

theorem comm_zero (i) : OnLarge K (32*b) (fun x => f.comm i x = 0) := by
  obtain ⟨j,hj⟩ := f.spare i
  have hh := ((f.CQ₀ i).inter ((f.CQ₀ i).pull (f.T j))).inter
    (((f.DQ₀ j).inter ((f.DQ₀ j).pull (f.U i))).inter
      (((f.actD j).pull (f.comm i)).inter ((f.actionX i).pull (f.comm j))))
  rw [show 32*b=12*b+12*b+(2*b+2*b+(b+3*b)) by omega]
  refine hh.mono ?_
  intro x hx
  have hl : C.W (C.D j * (C.minor i * f.Q x)) j.succ = f.comm i x := by
    rw [hx.1.1,add_assoc,mul_add,hx.2.1.2,map_add,Pi.add_apply,C.read_G hx.2.2.1]
    simp [map_sub,f.Q_read,C.wx,row]
  rw [← hl,mul_left_comm,hx.2.1.1,mul_sub,map_sub,Pi.sub_apply,
    f.read_CQ j _ hx.1.2,hx.2.2.2,map_add,Pi.add_apply,f.P_read,ite_eq_right hj,C.wx]
  simp

theorem TV (i) : OnLarge K (32*b) (fun x => f.T i (f.V x) = f.V (f.T i x)) :=
  (f.comm_zero i).mono fun _ hx => sub_eq_zero.mp hx

theorem DQ (i) : OnLarge K (34*b) (fun x => C.D i*f.Q x = f.Q (f.T i x)) := by
  rw [show 34*b=2*b+32*b by omega]
  exact ((f.DQ₀ i).inter (f.comm_zero i)).mono fun _ hx => by rw [hx.1,hx.2,map_zero,sub_zero]

theorem CQ₁ (i) : OnLarge K (44*b) (fun x =>
    C.minor i*f.Q x = f.Q (f.U i x) + C.X (f.rest i x)) := by
  rw [show 44*b=12*b+32*b by omega]
  exact ((f.CQ₀ i).inter (f.comm_zero i)).mono fun _ hx => by rw [hx.1,hx.2,map_zero,add_zero]

theorem TU (j i) : OnLarge K (156*b) (fun x => f.T j (f.U i x) = f.U i (f.T j x)) := by
  rw [show 156*b=44*b+44*b+(34*b+34*b) by omega]
  refine (((f.CQ₁ i).inter ((f.CQ₁ i).pull (f.T j))).inter
    ((f.DQ j).inter ((f.DQ j).pull (f.U i)))).mono ?_
  intro x hx
  have hh := congrArg (fun y => C.W y 0) (mul_left_comm (C.D j) (C.minor i) (f.Q x))
  rw [hx.1.1,mul_add,hx.2.2,hx.2.1,hx.1.2] at hh
  simpa [map_add,f.Q_read,C.wx,C.dx,row] using hh

end MMField.Pencil.Frame
