module

public import MMField.TwoRows
public import MMField.ChartJets
public import MMField.Orbit

@[expose] public section

/-! The two positive rows in a full 3 by 3 chart. The smaller parameter
space is the intersection of the two allowed row projections. -/

noncomputable section
namespace MMField.Chart
open Module LinearMap Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {m r δ b : ℕ} (C : Chart K 3 3 m r)

def tail : (Fin 2 → Vec K m) →ₗ[K] Vec K r :=
  ∑ j : Fin 2, (C.X j.succ).comp (LinearMap.proj j)

theorem tail_eval (x : Fin 2 → Vec K m) (a b l) :
    C.W l (C.D a b * C.tail x) =
      ∑ j : Fin 2, if l = a ∧ b = j.succ then x j else 0 := by
  simp only [tail, LinearMap.sum_apply,Finset.mul_sum,map_sum,C.eval,comp_apply,proj_apply]

theorem tail_pos (x : Fin 2 → Vec K m) (a) (b : Fin 2) (l) :
    C.W l (C.D a b.succ * C.tail x) = if l = a then x b else 0 := by
  rw [tail_eval]
  by_cases h : l = a <;> simp [h]

theorem tail_zero (x : Fin 2 → Vec K m) (a l) :
    C.W l (C.D a 0 * C.tail x) = 0 := by
  rw [tail_eval]
  exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm (Fin.succ_ne_zero j)]

theorem tail_mem (x) : C.tail x ∈ LinearMap.range C.encode := by
  rw [tail,LinearMap.sum_apply]
  exact Submodule.sum_mem _ (fun j _ => C.slot_mem _ _)

theorem tail_row (i : Fin 2) (x) : C.tail (MMField.row (K:=K) i x) = C.X i.succ x := by
  simp only [tail,LinearMap.sum_apply,comp_apply,proj_apply,MMField.row,LinearMap.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

def normal (C : Chart K 3 3 m r) : Normal K 2 2 m r 2 where
  W := { toFun := fun x => Matrix.of (C.output x)
         map_add' := by intro x y; rw [map_add]; rfl
         map_smul' := by intro c x; rw [map_smul]; rfl }
  π := { toFun := fun A i => A i.succ
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
  X := C.tail
  Y := C.X 0
  D := fun i => C.D i.succ 0
  E := fun j => C.D 0 j.succ
  onto := by
    intro Z
    obtain ⟨x,hx⟩ := C.output_onto (fun i j => Z i j)
    exact ⟨x,congrArg Matrix.of hx⟩
  inj := by
    intro x y he
    funext j
    have hh := congrArg (fun v => C.W 0 (C.D 0 j.succ * v)) he
    simpa [C.tail_pos] using hh
  wx := by
    intro x
    ext l j
    change C.W l (C.tail x) j = 0
    simp [tail, C.base]
  dx := by
    intro a x
    ext l j
    exact congrFun (C.tail_zero x a.succ l) j
  ex := by
    intro b x
    ext l j
    change C.W l (C.D 0 b.succ * C.tail x) j = C.W l (C.X 0 (x b)) j
    simp [C.tail_pos,C.base]
  py := by
    intro x
    funext i
    change C.W i.succ (C.X 0 x) = 0
    simp [C.base]
  dy := by
    intro i x
    funext j
    change C.W j.succ (C.D i.succ 0 * C.X 0 x) = _
    simp [C.eval, MMField.row,Pi.single_apply,eq_comm]

abbrev S := C.normal.core.wide

theorem jdim (hδ : r = 6*m + δ) : finrank K C.normal.J = finrank K (Vec K m) + δ := by
  have hh := C.normal.dim
  rw [show finrank K (Vec K m) = m by simp [Vec]]
  omega

theorem sdim (hδ : r = 6*m+δ) : 3*m ≤ 4*finrank K C.S + 5*δ := by
  have hh := (C.normal.core.gaps (C.jdim hδ)).2.1
  rwa [show finrank K (Vec K m) = m by simp [Vec]] at hh

def cls (T : V →ₗ[K] Vec K r) (ht : LinearMap.range T ≤ C.null) : V →ₗ[K] C.normal.J :=
  (LinearMap.range C.normal.xMap).mkQ.comp
    (T.codRestrict (ker C.normal.W) (fun x => by
      have hh := mem_ker.mp (ht (LinearMap.mem_range_self T x))
      change Matrix.of (C.output (T x)) = (0 : Mat K 3 m)
      rw [hh]; rfl))

omit [FiniteDimensional K V] in
theorem cls_zero {T : V →ₗ[K] Vec K r} (ht : LinearMap.range T ≤ C.null) (x) :
    C.cls T ht x = 0 ↔ T x ∈ LinearMap.range C.tail := by
  let z : ker C.normal.W := ⟨T x,by
    have he := mem_ker.mp (ht (LinearMap.mem_range_self T x))
    apply mem_ker.mpr
    change Matrix.of (C.output (T x)) = (0 : Mat K 3 m)
    rw [he]; rfl⟩
  change (LinearMap.range C.normal.xMap).mkQ z = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y,hy⟩ => ⟨y,congrArg Subtype.val hy⟩,fun ⟨y,hy⟩ => ⟨y,Subtype.ext hy⟩⟩

theorem cancelB (hδ : r = 6*m + δ) (i : Fin 2)
    {T : V →ₗ[K] Vec K r} (ht : LinearMap.range T ≤ C.null) {P : V → Prop}
    (hp : OnLarge K b P)
    (h : ∀ x, P x → ∀ l : Fin 2, C.W l.succ (C.D i.succ 0 * T x) = 0) :
    OnLarge K (b+6*δ) (fun x => P x ∧ T x ∈ LinearMap.range C.tail) := by
  have he (x) (hx : P x) : C.cls T ht x ∈ ker (C.normal.core.B i) :=
    mem_ker.mpr (funext (h x hx))
  refine hp.trim (C.cls T ht) he (D:=⊥) bot_le ?_ ?_
  · rw [finrank_bot,zero_add]
    exact C.normal.core.single_kernel (C.jdim hδ) i
  · intro x hx hh
    exact ⟨hx,(C.cls_zero ht x).mp hh⟩

end MMField.Chart
