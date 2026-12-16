module

public import MMField.Growth
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

/-! Working with identities on large subspaces. A cost is an upper
bound on the codimension discarded to make a statement exact. -/
noncomputable section
namespace MMField
open Module LinearMap Submodule

def OnLarge (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (b : ℕ) (P : V → Prop) : Prop :=
  ∃ U : Submodule K V, finrank K V ≤ finrank K U + b ∧ ∀ x ∈ U, P x

namespace OnLarge

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {a b : ℕ} {P Q : V → Prop}

theorem mono (h : OnLarge K a P) (hh : ∀ x, P x → Q x) : OnLarge K a Q := by
  obtain ⟨U,hu,hp⟩ := h
  exact ⟨U,hu,fun x hx => hh x (hp x hx)⟩

theorem relax (h : OnLarge K a P) (ha : a ≤ b) : OnLarge K b P := by
  obtain ⟨U,hu,hp⟩ := h
  exact ⟨U,hu.trans (Nat.add_le_add_left ha _),hp⟩

theorem all (h : ∀ x, P x) : OnLarge K b P :=
  ⟨⊤,by rw [finrank_top]; omega,fun x _ => h x⟩

variable [FiniteDimensional K V]

theorem inter (h : OnLarge K a P) (h' : OnLarge K b Q) :
    OnLarge K (a+b) (fun x => P x ∧ Q x) := by
  obtain ⟨U,hu,hp⟩ := h
  obtain ⟨W,hw,hq⟩ := h'
  refine ⟨U ⊓ W,?_,fun x hx => ⟨hp x hx.1,hq x hx.2⟩⟩
  have := U.finrank_sup_add_finrank_inf_eq W
  have := (U ⊔ W : Submodule K V).finrank_le
  omega

theorem many [Fintype ι] {R : ι → V → Prop} (h : ∀ i, OnLarge K a (R i)) :
    OnLarge K (Fintype.card ι * a) (fun x => ∀ i, R i x) := by
  classical
  have he (s : Finset ι) : OnLarge K (s.card * a) (fun x => ∀ i ∈ s, R i x) := by
    induction s using Finset.induction_on with
    | empty => exact all (by simp)
    | insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact (ih.inter (h i)).mono (by simp_all only [Finset.forall_mem_insert]; tauto)
  simpa using he Finset.univ

theorem rank_le (T : V →ₗ[K] W) (h : OnLarge K a (fun x => T x = 0)) :
    finrank K (LinearMap.range T) ≤ a := by
  obtain ⟨U,hu,hp⟩ := h
  have hi := finrank_mono (show U ≤ ker T from fun x hx => mem_ker.mpr (hp x hx))
  have := T.finrank_range_add_finrank_ker
  omega

variable [FiniteDimensional K W]

theorem into (T : V →ₗ[K] W) {D E : Submodule K W} (hT : LinearMap.range T ≤ E)
    (hd : D ≤ E) (he : finrank K E ≤ finrank K D + a) :
    OnLarge K a (fun x => T x ∈ D) := by
  let f := T.codRestrict E (fun x => hT (LinearMap.mem_range_self T x))
  let D' := D.comap E.subtype
  let g := D'.mkQ.comp f
  refine ⟨ker g,?_,?_⟩
  · have hh := D'.finrank_quotient_add_finrank
    have hh' : finrank K D' = finrank K D := (Submodule.comapSubtypeEquivOfLe hd).finrank_eq
    have hr := (LinearMap.range g).finrank_le
    have := g.finrank_range_add_finrank_ker
    omega
  · intro x hx
    exact (Submodule.Quotient.mk_eq_zero D').mp (mem_ker.mp hx)

theorem pull {R : W → Prop} (h : OnLarge K a R) (T : V →ₗ[K] W) :
    OnLarge K a (fun x => R (T x)) := by
  obtain ⟨U,hu,hp⟩ := h
  exact (into T le_top (D:=U) le_top (by rwa [finrank_top])).mono (fun x => hp (T x))

theorem close [Fintype ι] (h : OnLarge K a P) (T : ι → V →ₗ[K] V) :
    OnLarge K (a + Fintype.card ι * a) (fun x => P x ∧ ∀ i, P (T i x)) :=
  h.inter (many fun i => h.pull (T i))

end OnLarge
end MMField
