module

public import MMField.AllSlots
public import MMField.JetGrowth

@[expose] public section

/-! The jet representation built from a chart. The ordered pair (0,0)
is omitted. All remaining directions are recovered by applying W to
the appropriate slot, including the directions with inner index zero. -/

noncomputable section
namespace MMField.Chart
open Module LinearMap Submodule
variable {K : Type*} [Field K] {p q m r δ b : ℕ} [NeZero p] [NeZero q]
  (C : Chart K p q m r)

abbrev Dir (p q : ℕ) [NeZero p] [NeZero q] :=
  {u : Fin p × Fin q // u ≠ (0,0)}

theorem dir_card (p q : ℕ) [NeZero p] [NeZero q] :
    Fintype.card (Dir p q) = p*q-1 := by
  simp [Dir,Fintype.card_subtype_compl]

def point (t : Fin r) (u : Dir p q) := C.D u.val.1 u.val.2 t

def corr (u : Dir p q) (j : Fin q) : Vec K m →ₗ[K] Vec K r :=
  (if u.val.2 = j then C.P u.val.1 else 0) -
    if j = 0 then (C.P 0).comp (C.T u.val.1 u.val.2) else 0

theorem corr_eq (u : Dir p q) (j x) :
    C.corr u j x = (if u.val.2 = j then C.P u.val.1 x else 0) -
      if j = 0 then C.P 0 (C.T u.val.1 u.val.2 x) else 0 := by
  rw [corr,LinearMap.sub_apply]
  split_ifs <;> rfl

def jets : Vec K m →ₗ[K] Jets.Space K (Fin r) (Dir p q) (Fin q × Fin r) where
  toFun x := (C.P 0 x,fun v => C.X v.1 x v.2,fun u v => C.corr u v.1 x v.2)
  map_add' x y := by ext <;> simp
  map_smul' t x := by ext <;> simp

theorem jets_first : Function.Injective fun v => (C.jets v).1 := by
  intro x y he
  change C.P 0 x = C.P 0 y at he
  simpa [C.P_eval] using congrArg (C.W 0) he

theorem corr_read (u v : Dir p q) (x) :
    C.W u.val.1 (C.corr v u.val.2 x) = if u = v then x else 0 := by
  have hh : ¬(u.val.1 = 0 ∧ u.val.2 = 0) :=
    fun h => u.property (Prod.ext h.1 h.2)
  rw [corr_eq,map_sub,apply_ite (C.W _),apply_ite (C.W _),C.P_eval,C.P_eval,map_zero]
  have he : u = v ↔ u.val.1 = v.val.1 ∧ u.val.2 = v.val.2 :=
    Subtype.ext_iff.trans Prod.ext_iff
  simp only [he]
  split_ifs <;> grind [sub_zero]

theorem jets_joint (x : Dir p q → Vec K m)
    (h : ∀ a, ∑ i, (C.jets (x i)).2.2 i a = 0) : x = 0 := by
  funext u
  have he : ∑ i, C.corr i u.val.2 (x i) = 0 := by
    funext t
    rw [Finset.sum_apply]
    exact h (u.val.2,t)
  have hh := congrArg (C.W u.val.1) he
  simpa [map_sum,corr_read] using hh

theorem jet_input {x : Vec K m} (h : C.Complete x) (u : Dir p q) (j) :
    C.D u.val.1 u.val.2 * C.X j x - C.corr u j x = C.X j (C.T u.val.1 u.val.2 x) := by
  rw [corr_eq]
  by_cases hj : j = 0
  · subst j
    have hh := h.2 u.val.1 u.val.2
    rw [R_apply,sub_eq_zero] at hh
    rw [ite_eq_left rfl,sub_eq_iff_eq_add.mp hh]
    abel
  · rw [C.positive h.1.1 _ _ hj,ite_eq_right hj,sub_zero,add_sub_cancel_right]

/-- Commuting the two diagonals means that only Tᵤ x needs to be
ready. No simultaneous condition on all the other Tᵥ x is necessary. -/
theorem jet_corr {x : Vec K m} (u : Dir p q) (h : C.Ready x)
    (ht : C.Ready (C.T u.val.1 u.val.2 x)) (v : Dir p q) (j) :
    C.D u.val.1 u.val.2 * C.corr v j x =
      C.corr v j (C.T u.val.1 u.val.2 x) := by
  have he : C.D u.val.1 u.val.2 * C.P 0 (C.T v.val.1 v.val.2 x) =
      C.P 0 (C.T v.val.1 v.val.2 (C.T u.val.1 u.val.2 x)) := by
    rw [← C.P_action h _ _ 0,mul_left_comm,C.P_action h _ _ 0,C.P_action ht]
  rw [corr_eq,corr_eq,mul_sub,mul_ite,mul_ite,mul_zero,C.P_action h,he]

def error (u : Dir p q) :=
  Jets.errorMap C.point (Prod.snd : Fin q × Fin r → Fin r) C.jets
    (fun v => C.T v.val.1 v.val.2) u

theorem error_zero {x : Vec K m} (u : Dir p q) (h : C.Complete x)
    (ht : C.Ready (C.T u.val.1 u.val.2 x)) : C.error u x = 0 := by
  apply sub_eq_zero.mpr
  apply Prod.ext
  · exact C.P_action h.1 _ _ 0
  apply Prod.ext
  · funext v
    exact congrFun (C.jet_input h u v.1) v.2
  · funext i v
    exact congrFun (C.jet_corr u h.1 ht i v.1) v.2

theorem error_bound (hδ : r = (p+q)*m+δ) (hs : OnLarge K b C.Clean) (u : Dir p q) :
    finrank K (LinearMap.range (C.error u)) ≤
      ((b+(p*q)*b) + p*q*(δ+b)) + (b+(p*q)*b) := by
  apply OnLarge.rank_le
  apply ((C.complete_large hδ hs).inter ((C.ready_large hs).pull
    (C.T u.val.1 u.val.2))).mono
  exact fun _ h => C.error_zero u h.1 h.2

end MMField.Chart
