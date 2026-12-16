module

public import MMField.Growth

@[expose] public section

/-! Petridis' dimension argument for a finite set of commuting linear
operators. They need not be diagonalizable. In particular this covers
the action on values and first derivatives. -/

noncomputable section
namespace MMField.Operators
open Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def step (S : Set (Module.End K V)) (U : Submodule K V) : Submodule K V :=
  ⨆ f ∈ S, U.map f

theorem mem_step {S : Set (Module.End K V)} {U : Submodule K V}
    {f : Module.End K V} (hf : f ∈ S) {x : V} (hx : x ∈ U) : f x ∈ step S U :=
  (le_iSup₂ (f := fun g (_ : g ∈ S) => U.map g) f hf) (Submodule.mem_map_of_mem hx)

theorem step_le {S : Set (Module.End K V)} {U W : Submodule K V}
    (h : ∀ f ∈ S, ∀ x ∈ U, f x ∈ W) : step S U ≤ W := by
  refine iSup₂_le fun f hf => ?_
  rintro _ ⟨x,hx,rfl⟩
  exact h f hf x hx

theorem step_insert (S : Set (Module.End K V)) (f : Module.End K V) (U : Submodule K V) :
    step (insert f S) U = step S U ⊔ U.map f := by
  apply le_antisymm
  · apply step_le
    rintro g (rfl | hg) x hx
    · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)
    · exact Submodule.mem_sup_left (mem_step hg hx)
  · refine sup_le (step_le fun g hg x hx => mem_step (Set.mem_insert_of_mem _ hg) hx) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact mem_step (Set.mem_insert _ _) hx

theorem step_map {A : Set (Module.End K V)} {T : Module.End K V}
    (hc : ∀ a ∈ A, Commute T a) (U : Submodule K V) :
    step A (U.map T) = (step A U).map T := by
  unfold step
  simp only [Submodule.map_iSup]
  refine iSup_congr fun a => iSup_congr fun ha => ?_
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (fun f => U.map f) (hc a ha).eq.symm

/-- A finite family of words represents the iterated operation. -/
theorem words (A : Set (Module.End K V)) (ha : A.Finite)
    (hc : ∀ a ∈ A, ∀ b ∈ A, Commute a b) (j : ℕ) :
    ∃ B : Set (Module.End K V), B.Finite ∧ (∀ b ∈ B, ∀ a ∈ A, Commute b a) ∧
      ∀ U, step B U = (step A)^[j] U := by
  induction j with
  | zero =>
    refine ⟨{1},Set.finite_singleton _,?_,?_⟩
    · rintro b hb a _
      rw [Set.mem_singleton_iff.mp hb]
      exact Commute.one_left _
    · intro U
      simp [step,show (1 : Module.End K V) = LinearMap.id from rfl,Submodule.map_id]
  | succ j ih =>
    obtain ⟨B,hB,hcB,he⟩ := ih
    refine ⟨Set.image2 (· * ·) A B,ha.image2 _ hB,?_,?_⟩
    · rintro _ ⟨a,ha,b,hb,rfl⟩ c hh
      exact (hc a ha c hh).mul_left (hcB b hb c hh)
    · intro U
      rw [Function.iterate_succ_apply',← he]
      apply le_antisymm
      · apply step_le
        rintro _ ⟨a,ha,b,hb,rfl⟩ x hx
        exact mem_step ha (mem_step hb hx)
      · refine iSup₂_le fun a ha => Submodule.map_le_iff_le_comap.mpr ?_
        apply step_le
        intro b hb x hx
        exact mem_step (Set.mem_image2_of_mem ha hb : a*b ∈ Set.image2 (· * ·) A B) hx

variable [FiniteDimensional K V]

theorem growth_step (A : Set (Module.End K V)) (U : Submodule K V)
    (hmin : ∀ X ≤ U, finrank K (step A U) * finrank K X ≤ finrank K (step A X) * finrank K U)
    (B : Set (Module.End K V)) (hb : B.Finite) (hc : ∀ b ∈ B, ∀ a ∈ A, Commute b a) :
    finrank K (step B (step A U)) * finrank K U ≤ finrank K (step A U) * finrank K (step B U) := by
  induction B, hb using Set.Finite.induction_on with
  | empty =>
    have he (X : Submodule K V) : step ∅ X = ⊥ := bot_unique (step_le (by simp))
    rw [he,he,finrank_bot,zero_mul,mul_zero]
  | @insert T B _ _ ih =>
    have hT := hc T (Set.mem_insert _ _)
    have hB := fun b (h : b ∈ B) => hc b (Set.mem_insert_of_mem _ h)
    specialize ih hB
    let X := U ⊓ (step B U).comap T
    let Y := step A U ⊓ (step B (step A U)).comap T
    have hXY : step A X ≤ Y := by
      apply step_le
      intro a ha x hx
      refine ⟨mem_step ha hx.1,?_⟩
      change T (a x) ∈ step B (step A U)
      rw [show T (a x) = a (T x) from DFunLike.congr_fun (hT a ha).eq x]
      have hAB : step A (step B U) ≤ step B (step A U) := by
        unfold step
        simp only [Submodule.map_iSup]
        refine iSup₂_le fun a ha => iSup₂_le fun b hb => ?_
        apply le_iSup_of_le b
        apply le_iSup_of_le hb
        apply le_iSup_of_le a
        apply le_iSup_of_le ha
        rw [← Submodule.map_comp, ← Submodule.map_comp]
        exact le_of_eq (congrArg (fun f => U.map f) (hB b hb a ha).eq.symm)
      exact hAB (mem_step ha hx.2)
    have h := (hmin X inf_le_left).trans
      (Nat.mul_le_mul_right _ (finrank_mono hXY))
    have hg := congrArg (fun z : ℕ => z * finrank K U)
      (Growth.gain T (step B (step A U)) (step A U))
    have hg' := congrArg (fun z : ℕ => finrank K (step A U) * z)
      (Growth.gain T (step B U) U)
    rw [step_insert,step_insert]
    dsimp only [X,Y] at h
    simp only [Nat.add_mul, Nat.mul_add] at hg hg'
    omega

theorem petridis (A : Set (Module.End K V)) (ha : A.Finite)
    (hc : ∀ a ∈ A, ∀ b ∈ A, Commute a b) (U : Submodule K V) (hu : 0 < finrank K U) :
    ∃ W ≤ U, 0 < finrank K W ∧ ∀ j : ℕ,
      finrank K ((step A)^[j] W) * (finrank K U)^j ≤ (finrank K (step A U))^j * finrank K W := by
  obtain ⟨W,hW,hw,h⟩ := Growth.min_pair (fun X => X ≤ U) (fun X => finrank K (step A X))
    (fun X => finrank K X) (finrank K V)
    (fun X => ⟨(step A X).finrank_le, X.finrank_le⟩) U le_rfl hu
  refine ⟨W,hW,hw,?_⟩
  intro j
  induction j with
  | zero => simp; exact le_rfl
  | succ j ih =>
    obtain ⟨B,hb,hcB,he⟩ := words A ha hc j
    have h₀ := growth_step A W (fun X hX => h X (hX.trans hW)) B hb hcB
    rw [he,he] at h₀
    have h₁ := Nat.mul_le_mul_right (finrank K U) h₀
    have h₂ := Nat.mul_le_mul_right (finrank K ((step A)^[j] W)) (h U le_rfl)
    rw [Nat.mul_right_comm (finrank K (step A W))] at h₁
    have h₃ := h₁.trans h₂
    rw [Nat.mul_right_comm, Nat.mul_right_comm (finrank K (step A U))] at h₃
    have h₄ := Nat.le_of_mul_le_mul_right h₃ hw
    rw [Function.iterate_succ_apply,pow_succ',pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ h₄).trans (by
      rw [Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih)

end MMField.Operators
