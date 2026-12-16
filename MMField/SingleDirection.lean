module

public import MMField.DefectBounds
public import MMField.Codimension

@[expose] public section

/-! A bound for each individual direction with at least four rows.
Project the relations to two selected positions. Each remaining position
other than the pivot then supplies one more copy of the pivot image. -/

noncomputable section
namespace MMField.Core
open Module LinearMap Submodule

variable {K M J : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup J]
    [Module K J] [FiniteDimensional K J] {d k δ : ℕ} (C : Core K M J d k)

theorem rel_count (i : Fin d) (s : Finset (Fin d)) (hi : i ∉ s)
    (V : Submodule K ↥(ker C.total))
    (hv : ∀ j ∈ s, ∀ x, C.rel j i x ∈ V) :
    s.card * finrank K (LinearMap.range (C.F i)) ≤ finrank K V := by
  induction s using Finset.induction_on generalizing V with
  | empty => simp
  | insert j s hj ih =>
    have hji : j ≠ i := fun e => hi (e ▸ Finset.mem_insert_self _ _)
    have h₀ : LinearMap.range (C.F i) ≤ V.map (C.take j) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_,hv j (Finset.mem_insert_self _ _) x,C.take_rel hji x⟩
    have h₁ := ih (fun h => hi (Finset.mem_insert_of_mem h))
      (V ⊓ ker (C.take j)) (fun l hl x => ⟨hv _ (Finset.mem_insert_of_mem hl) x,
        mem_ker.mpr (C.take_other (fun e : j = l => hj (e.symm ▸ hl)) hji x)⟩)
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul, Nat.add_comm,
      ← Growth.rank_restrict (C.take j) V]
    exact Nat.add_le_add (finrank_mono h₀) h₁

theorem single_count {i a b c : Fin d}
    (hia : i ≠ a) (hic : i ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : finrank K (LinearMap.range (C.F i) ⊔ LinearMap.range (C.F a) : Submodule K J) ≤
      finrank K (LinearMap.range (C.F i) ⊔ LinearMap.range (C.F b) : Submodule K J)) :
    finrank K C.images + (d-2)*finrank K (LinearMap.range (C.F i)) ≤
      finrank K (ker C.total) := by
  let I := LinearMap.range (C.F i)
  let A := (I ⊔ LinearMap.range (C.F a) : Submodule K J)
  let B := (I ⊔ LinearMap.range (C.F b) : Submodule K J)
  let P := LinearMap.range (C.take a)
  let V := ker (C.take a)
  let W := (V ⊓ ker (C.take c) : Submodule K ↥(ker C.total))
  have hp (j) (hj : a ≠ j) : LinearMap.range (C.F j) ≤ P := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,C.take_rel hj x⟩
  have he : C.images ≤ P ⊔ A := by
    apply iSup_le
    intro j
    by_cases h : a = j
    · subst j
      exact le_sup_right.trans le_sup_right
    · exact (hp j h).trans le_sup_left
  have hf : I ≤ P ⊓ A := le_inf (hp i (Ne.symm hia)) le_sup_left
  have hh (j) (hj : a ≠ j) (hj' : c ≠ j) :
      LinearMap.range (C.F j) ≤ V.map (C.take c) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,mem_ker.mpr (C.take_other hac hj x),C.take_rel hj' x⟩
  have hb : B ≤ V.map (C.take c) :=
    sup_le (hh i (Ne.symm hia) (Ne.symm hic)) (hh b hab (Ne.symm hbc))
  let s := ((Finset.univ.erase a).erase c).erase i
  have hs : s.card = d-3 := by
    unfold s
    rw [Finset.card_erase_of_mem (by simp [hia,hic]),
      Finset.card_erase_of_mem (by simp [Ne.symm hac]),Finset.card_erase_of_mem
        (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have hw : (d-3)*finrank K I ≤ finrank K W := by
    rw [← hs]
    refine C.rel_count i s (by simp [s]) W ?_
    intro j hj x
    simp only [s,Finset.mem_erase,Finset.mem_univ,and_true] at hj
    exact ⟨mem_ker.mpr (C.take_other (Ne.symm hj.2.2) (Ne.symm hia) x),
      mem_ker.mpr (C.take_other (Ne.symm hj.2.1) (Ne.symm hic) x)⟩
  have hm := Nat.add_le_add (finrank_mono he) (finrank_mono hf)
  rw [P.finrank_sup_add_finrank_inf_eq A] at hm
  have h₀ : finrank K A ≤ finrank K (V.map (C.take c)) := hab'.trans (finrank_mono hb)
  have h₁ : finrank K P + finrank K V = finrank K (ker C.total) :=
    (C.take a).finrank_range_add_finrank_ker
  have h₂ : finrank K (V.map (C.take c)) + finrank K W = finrank K V :=
    Growth.rank_restrict _ _
  rw [show d-2 = d-3+1 by omega,Nat.succ_mul]
  change finrank K C.images + ((d-3)*finrank K I + finrank K I) ≤ _
  omega

theorem pivot_count (hd : 4 ≤ d) (i : Fin d) :
    finrank K C.images + (d-2)*finrank K (LinearMap.range (C.F i)) ≤
      finrank K (ker C.total) := by
  let f := Fin.castLEEmb hd
  let g := Equiv.swap (f 0) i
  let x (j : Fin 4) := g (f j)
  have hi : Function.Injective x := g.injective.comp f.injective
  have h₀ : x 0 = i := Equiv.swap_apply_left _ _
  rw [← h₀]
  rcases le_total (finrank K (LinearMap.range (C.F (x 0)) ⊔ LinearMap.range (C.F (x 1)) : Submodule K J))
    (finrank K (LinearMap.range (C.F (x 0)) ⊔ LinearMap.range (C.F (x 2)) : Submodule K J)) with h|h
  · apply C.single_count (c:=x 3) _ _ _ _ _ h <;> exact hi.ne (by decide)
  · apply C.single_count (c:=x 3) _ _ _ _ _ h <;> exact hi.ne (by decide)

theorem single_direction [FiniteDimensional K M] (hd : 4 ≤ d) (j : Fin k)
    (hδ : finrank K J = finrank K M + δ) (i : Fin d) :
    (d-2)*finrank K (LinearMap.range (C.F i)) ≤ d*δ := by
  have ht := (LinearMap.range C.total).finrank_sup_add_finrank_inf_eq (C.images.map (C.A j))
  rw [C.covered j, finrank_top] at ht
  have hx := C.total.finrank_range_add_finrank_ker
  have hy := Submodule.finrank_map_le (C.A j) C.images
  simp only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul,hδ,Nat.mul_add] at ht hx
  have he := C.pivot_count hd i
  omega

end MMField.Core
