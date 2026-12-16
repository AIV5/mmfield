module

public import MMField.PencilCancel

@[expose] public section

/-! All 2p-1 directions, in the order Dᵢ, Cᵢ, E. The two middle
components of the representation are X and H. -/

noncomputable section
namespace MMField.Pencil.Frame
open LinearMap Module Submodule
variable {K : Type*} [Field K] {d m r δ b n : ℕ} {C : Pencil K d m r} (f : C.Frame b)

abbrev Dir (d : ℕ) := Fin d ⊕ Fin d ⊕ Unit

theorem dir_card (d) : Fintype.card (Dir d) = d+d+1 := by simp [Dir,add_assoc]

def diag (C : Pencil K d m r) : Dir d → Vec K r
  | .inl i => C.D i
  | .inr (.inl i) => C.minor i
  | .inr (.inr _) => C.E

def op : Dir d → Module.End K (Vec K m)
  | .inl i => f.T i
  | .inr (.inl i) => f.U i
  | .inr (.inr _) => f.V

def firstCol : Dir d → Vec K m →ₗ[K] Vec K r
  | .inl _ => 0
  | .inr (.inl i) => f.P i
  | .inr (.inr _) => f.Q

def secondCol : Dir d → Vec K m →ₗ[K] Vec K r
  | .inl i => f.P i
  | .inr (.inl i) => -(f.Q.comp (f.U i))
  | .inr (.inr _) => 0

theorem base (u : Dir d) :
    OnLarge K (7203*b) (fun x => diag C u * f.Q x = f.Q (f.op u x)) := by
  rcases u with i|(i|i)
  · exact (f.DQ i).relax (by omega)
  · exact (f.CQ i).relax (by omega)
  · exact f.EQ

theorem pos (u : Dir d) (i) :
    OnLarge K (628*b) (fun x => diag C u * f.P i x = f.P i (f.op u x)) := by
  rcases u with j|(j|j)
  · exact (f.DP j i).relax (by omega)
  · exact (f.CP j i).relax (by omega)
  · exact f.EP i

theorem input (u : Dir d) : OnLarge K (3000*b) (fun x =>
    diag C u * C.X x - f.firstCol u x = C.X (f.op u x) ∧
    diag C u * f.H x - f.secondCol u x = f.H (f.op u x)) := by
  rcases u with i|(i|i)
  · refine (((f.actD i).inter (f.DH i)).relax (by omega : b+33*b ≤ 3000*b)).mono ?_
    intro x hx
    simp only [diag,op,firstCol,secondCol,LinearMap.zero_apply,sub_zero,hx.1,hx.2,add_sub_cancel_right,
      and_self]
  · refine (((f.actionX i).inter (f.CH i)).relax (by omega : 3*b+2365*b ≤ 3000*b)).mono ?_
    intro x hx
    simp only [diag,op,firstCol,secondCol,LinearMap.neg_apply,comp_apply,hx.1,hx.2]
    constructor <;> abel
  · refine (f.EH.relax (by omega : 265*b ≤ 3000*b)).mono ?_
    intro x hx
    simp [diag,op,firstCol,secondCol,Q_apply,hx]

theorem commute (u v : Dir d) : OnLarge K (28812*b)
    (fun x => f.op u (f.op v x) = f.op v (f.op u x)) := by
  rw [show 28812*b=7203*b+7203*b+(7203*b+7203*b) by omega]
  refine (((f.base u).inter (f.base v)).inter
    (((f.base u).pull (f.op v)).inter ((f.base v).pull (f.op u)))).mono ?_
  intro x hx
  apply f.Q_inj
  rw [← hx.2.1,← hx.2.2,← hx.1.1,← hx.1.2,mul_left_comm]

theorem both (u v : Dir d) : OnLarge K (37000*b) (fun x =>
    diag C u * f.firstCol v x = f.firstCol v (f.op u x) ∧
    diag C u * f.secondCol v x = f.secondCol v (f.op u x)) := by
  rcases v with i|(i|i)
  · refine ((f.pos u i).relax (by omega : 628*b ≤ 37000*b)).mono ?_
    intro x hx
    simp [firstCol,secondCol,hx]
  · have hh := ((f.pos u i).inter ((f.base u).pull (f.U i))).inter
      (f.commute u (.inr (.inl i)))
    refine (hh.relax (by omega : 628*b+7203*b+28812*b ≤ 37000*b)).mono ?_
    intro x hx
    have hc : f.op u (f.U i x) = f.U i (f.op u x) := hx.2
    simp only [firstCol,secondCol,hx.1.1,LinearMap.neg_apply,comp_apply,mul_neg,hx.1.2,hc,
      and_self]
  · refine ((f.base u).relax (by omega : 7203*b ≤ 37000*b)).mono ?_
    intro x hx
    simp [firstCol,secondCol,hx]

theorem joint (x : Dir d → Vec K m)
    (ha : ∑ i, f.firstCol i (x i) = 0)
    (hb : ∑ i, f.secondCol i (x i) = 0) : x = 0 := by
  simp only [Fintype.sum_sum_type,firstCol,secondCol,Fintype.sum_unique,LinearMap.zero_apply,
    Finset.sum_const_zero,zero_add,add_zero] at ha hb
  have hc (j) : x (.inr (.inl j)) = 0 := by
    have he := congrArg C.W ha
    rw [map_add,map_sum,Q_read] at he
    simpa [Finset.sum_apply,f.P_read,row] using congrFun he j.succ
  simp only [hc,map_zero,Finset.sum_const_zero,zero_add,add_zero] at ha hb
  funext u
  rcases u with i|(i|⟨⟩)
  · have he := congrArg C.W hb
    rw [map_sum] at he
    simpa [Finset.sum_apply,f.P_read] using congrFun he i.succ
  · exact hc i
  · exact f.Q_inj (ha.trans (map_zero _).symm)

end MMField.Pencil.Frame
