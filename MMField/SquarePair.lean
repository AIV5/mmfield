module

public import MMField.SquarePositive

@[expose] public section

/-! The two errors along the first column form a relation. On the
image of the pair map, symmetry forces its parameter into the square
of S, whose image has dimension at most twice the excess. -/

noncomputable section
namespace MMField.Chart
open Module LinearMap Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {m r δ b : ℕ} (C : Chart K 3 3 m r)

def residue (a b) := C.cls (C.R a b) (C.R_null a b)

def link : Vec K m →ₗ[K] (Fin 2 → C.normal.J) :=
  (MMField.row 0).comp (C.residue (Fin.succ (1:Fin 2)) 0) -
    (MMField.row 1).comp (C.residue (Fin.succ (0:Fin 2)) 0)

theorem link_kernel {x} (hx : C.Ready x) : C.link x ∈ ker C.normal.core.total := by
  apply mem_ker.mpr
  rw [link,LinearMap.sub_apply,comp_apply,comp_apply,map_sub,Core.total_row,Core.total_row,sub_eq_zero]
  funext l
  exact C.R_symm hx (Fin.succ (1:Fin 2)) 0 (Fin.succ (0:Fin 2)) 0 l.succ

theorem link_parameter {x y} (hy : C.normal.core.pairs y = C.link x) (i : Fin 2) :
    C.normal.core.F i y = C.residue i.succ 0 x := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simpa [Core.pairs,link,MMField.row] using congrFun hy 1
  · simpa [Core.pairs,link,MMField.row] using congrFun hy 0

theorem link_relation {x} (hx : C.Ready x) (he : C.link x ∈ LinearMap.range C.normal.core.pairs) :
    C.link x ∈ C.normal.core.relationSpace := by
  obtain ⟨y,hy⟩ := he
  refine ⟨y,C.normal.core.pair_parameter y ?_,hy⟩
  intro i j
  rw [C.link_parameter hy i]
  refine ⟨MMField.row (K:=K) i (C.residue 0 j.succ x),?_⟩
  rw [Core.total_row]
  funext l
  exact C.R_symm hx 0 j.succ i.succ 0 l.succ

def FirstTail (x : Vec K m) := ∀ i : Fin 2, C.R i.succ 0 x ∈ LinearMap.range C.tail

theorem link_zero {x} (hx : C.link x = 0) : C.FirstTail x := by
  intro i
  apply (C.cls_zero (C.R_null _ _) _).mp
  have he : C.normal.core.pairs 0 = C.link x := by rw [map_zero,hx]
  exact ((C.link_parameter he i).symm.trans (map_zero _))

theorem first_tail (hδ : r = 6*m+δ) :
    OnLarge K (5404*δ) (fun x : C.S => C.StableReady x.val ∧ C.FirstTail x.val) := by
  let L := C.link.comp C.S.subtype
  have h : OnLarge K (5400*δ+2*δ)
      (fun x : C.S => C.StableReady x.val ∧ C.link x.val ∈ C.normal.core.relationSpace) :=
    (C.stable_ready hδ).trim L (fun _ hx => C.link_kernel hx.1) C.normal.core.pairs_le
      (C.normal.core.gaps (C.jdim hδ)).2.2 (fun _ hx he => ⟨hx,C.link_relation hx.1 he⟩)
  rw [show 5404*δ = 5400*δ+2*δ+2*δ by omega]
  refine h.trim L (fun _ hx => hx.2) (D:=⊥) bot_le ?_ (fun _ hx he => ⟨hx.1,C.link_zero he⟩)
  rw [finrank_bot,zero_add]
  exact C.normal.core.relation_dim (C.jdim hδ)

end MMField.Chart
