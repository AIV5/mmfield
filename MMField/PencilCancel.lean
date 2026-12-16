module

public import MMField.PencilCommute

@[expose] public section

/-! The mixed action on Pⱼ makes Uᵢ injective on a large subspace.
This gives right cancellation on a large image, over arbitrary fields. -/

noncomputable section
namespace MMField.Pencil.Frame
open LinearMap Module Submodule
variable {K : Type*} [Field K] {d m r δ b n : ℕ} {C : Pencil K d m r} (f : C.Frame b)

theorem DP (j i) : OnLarge K (164*b) (fun x => C.D j*f.P i x = f.P i (f.T j x)) := by
  rw [show 164*b=3*b+3*b+(b+b)+156*b by omega]
  refine ((((f.actionX i).inter ((f.actionX i).pull (f.T j))).inter
    ((f.actD j).inter ((f.actD j).pull (f.U i)))).inter (f.TU j i)).mono ?_
  intro x hx
  have hh := mul_left_comm (C.D j) (C.minor i) (C.X x)
  rw [hx.1.1.1,mul_add,hx.1.2.2,hx.1.2.1,hx.1.1.2,hx.2] at hh
  exact add_right_cancel hh

theorem DZ (j) : OnLarge K b (fun x => C.D j*C.Z x = C.Z (f.T j x) + f.P j x) := by
  refine (f.actD j).mono ?_
  intro x hx
  rw [Z_apply,mul_add,mul_left_comm,hx,Z_apply,P_apply]
  abel

theorem DH (j) : OnLarge K (33*b) (fun x => C.D j*f.H x = f.H (f.T j x) + f.P j x) := by
  rw [show 33*b=b+32*b by omega]
  refine (((f.actD j).pull f.V).inter (f.TV j)).mono ?_
  intro x hx
  rw [H_apply,mul_add,hx.1,hx.2,H_apply,P_apply]
  abel

theorem CP (i j) : OnLarge K (228*b) (fun x => C.minor i*f.P j x = f.P j (f.U i x)) := by
  rw [show 228*b=19*b+19*b+(33*b+b)+156*b by omega]
  refine ((((f.actionZ i).inter ((f.actionZ i).pull (f.T j))).inter
    (((f.DH j).pull (f.U i)).inter (f.DZ j))).inter (f.TU j i)).mono ?_
  intro x hx
  have hh := mul_left_comm (C.D j) (C.minor i) (C.Z x)
  rw [hx.1.1.1,hx.1.2.1,hx.1.2.2,mul_add,hx.1.1.2,hx.2] at hh
  exact (add_left_cancel hh).symm

theorem cancelU (i) {c : ℕ} {P : Vec K m → Prop}
    (h : OnLarge K c (fun x => P (f.U i x))) : OnLarge K (c+231*b) P := by
  obtain ⟨H,hd,hh⟩ := h.inter ((f.actionX i).inter (f.CP i i))
  have hi : Function.Injective ((f.U i).domRestrict H) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hu : f.U i x.val = 0 := hx
    have ha := (hh _ x.property).2.1
    have hc := (hh _ x.property).2.2
    rw [hu,map_zero,add_zero] at ha
    rw [hu,map_zero] at hc
    have hz : f.P i x.val = 0 := by
      funext t
      have he : C.minor i t * f.P i x.val t = 0 := congrFun hc t
      rcases mul_eq_zero.mp he with h₀|h₀
      · rw [← ha,Pi.mul_apply,h₀,zero_mul]
        rfl
      · exact h₀
    apply Subtype.ext
    have he := f.P_read i x.val i
    rw [hz,map_zero,ite_eq_left rfl] at he
    exact he.symm
  refine ⟨LinearMap.range ((f.U i).domRestrict H),?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    omega
  · rintro _ ⟨x,rfl⟩
    exact (hh _ x.property).1

def index : Fin d := ⟨0,by have := f.rows; omega⟩

theorem square : OnLarge K (263*b) (fun x => f.A x = f.V (f.V x)) := by
  rw [show 263*b=32*b+231*b by omega]
  exact f.cancelU f.index (f.quadratic _)

theorem TA (i) : OnLarge K (590*b) (fun x => f.T i (f.A x) = f.A (f.T i x)) := by
  rw [show 590*b=263*b+263*b+(32*b+32*b) by omega]
  refine ((f.square.inter (f.square.pull (f.T i))).inter
    ((f.TV i).inter ((f.TV i).pull f.V))).mono ?_
  intro x hx
  rw [hx.1.1,hx.1.2,hx.2.2,hx.2.1]

theorem EP (i) : OnLarge K (628*b) (fun x => C.E*f.P i x = f.P i (f.V x)) := by
  rw [show 628*b=6*b+(32*b+590*b) by omega]
  refine ((f.EP₀ i).inter ((f.comm_zero i).inter (f.TA i))).mono ?_
  intro x hx
  rw [hx.1,hx.2.1,hx.2.2,sub_self,map_zero,map_zero,add_zero,add_zero]

theorem VU (i) : OnLarge K (1712*b) (fun x => f.V (f.U i x) = f.U i (f.V x)) := by
  rw [show 1712*b=628*b+628*b+(228*b+228*b) by omega]
  refine (((f.EP i).inter ((f.EP i).pull (f.U i))).inter
    ((f.CP i i).inter ((f.CP i i).pull f.V))).mono ?_
  intro x hx
  have hh := mul_left_comm C.E (C.minor i) (f.P i x)
  rw [hx.2.1,hx.1.2,hx.1.1,hx.2.2] at hh
  simpa [f.P_read] using congrArg (fun y => C.W y i.succ) hh

theorem CQ (i) : OnLarge K (2346*b) (fun x => C.minor i*f.Q x = f.Q (f.U i x)) := by
  rw [show 2346*b=44*b+(590*b+1712*b) by omega]
  refine ((f.CQ₁ i).inter ((f.TA i).inter (f.VU i))).mono ?_
  intro x hx
  rw [hx.1,rest_apply,hx.2.1,hx.2.2,sub_self,zero_add,sub_self,map_zero,add_zero]

theorem CH (i) : OnLarge K (2365*b) (fun x =>
    C.minor i*f.H x = f.H (f.U i x) - f.Q (f.U i x)) := by
  rw [show 2365*b=19*b+2346*b by omega]
  refine ((f.actionZ i).inter (f.CQ i)).mono ?_
  intro x hx
  rw [H_eq,mul_sub,hx.1,hx.2]

theorem EH : OnLarge K (265*b) (fun x => C.E*f.H x = f.H (f.V x)) := by
  rw [show 265*b=2*b+263*b by omega]
  refine (f.split.inter f.square).mono ?_
  intro x hx
  rw [H_apply,mul_add,← F_apply,hx.1,G_apply,hx.2,H_apply]
  abel

theorem EQ : OnLarge K (7203*b) (fun x => C.E*f.Q x = f.Q (f.V x)) := by
  let i := f.index
  rw [show 7203*b=(2365*b+2365*b+(265*b+265*b)+1712*b)+231*b by omega]
  apply f.cancelU i
  refine ((((f.CH i).inter ((f.CH i).pull f.V)).inter
    (f.EH.inter (f.EH.pull (f.U i)))).inter (f.VU i)).mono ?_
  intro x hx
  have hh := mul_left_comm C.E (C.minor i) (f.H x)
  rw [hx.1.1.1,mul_sub,hx.1.2.2,hx.1.2.1,hx.1.1.2,← hx.2] at hh
  exact sub_right_inj.mp hh

end MMField.Pencil.Frame
