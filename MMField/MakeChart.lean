module

public import MMField.Chart

@[expose] public section

/-! Constructing the full diagonal table from the original algorithm.
The estimates only use three of the positive output coordinates. -/

noncomputable section
namespace MMField
open Normalize Module LinearMap

variable {K : Type*} [Field K] {p q m r d k δ : ℕ}

namespace Chart
variable [NeZero p] [NeZero q] (C : Chart K p q m r)

def Start (x : Vec K m) : Prop :=
  ∀ i j, j ≠ 0 → C.D (C.row i) 0 * C.X j x ∈ LinearMap.range C.encode

end Chart

namespace Normalize

def basis (u : Vec K (p+1)) (a : Fin (p+1)) :=
  if a = 0 then u else Pi.single a (1 : K)

def out (u : Vec K (p+1)) (a : Fin (p+1)) : Mat K (p+1) m →ₗ[K] Vec K m where
  toFun A i := if a = 0 then A 0 i else A a i - u a * A 0 i
  map_add' A B := by funext i; split <;> simp [mul_add]; ring
  map_smul' t A := by funext i; split <;> simp [mul_sub,mul_left_comm]

theorem out_rect {u : Vec K (p+1)} (hu : u 0 = 1) (a l : Fin (p+1)) (x : Vec K m) :
    out u l (rect (basis u a) x) = if l = a then x else 0 := by
  funext i
  by_cases ha : a = 0
  · subst a
    by_cases hl : l = 0 <;> simp [rect,out,basis,hu,hl]
  · by_cases hl : l = 0
    · simp [rect,out,basis,ha,hl,Ne.symm ha]
    · by_cases he : l = a <;> simp [rect,out,basis,ha,hl,he,Ne.symm ha,Pi.single_apply]

def slot (v : Vec K (k+1)) (j : Fin (k+1)) : Vec K m →ₗ[K] Mat K (k+1) m :=
  Fin.cases headMap (fun b => (tailMap v).comp (MMField.row b)) j

theorem slot_eval (u : Vec K (p+1)) {v : Vec K (k+1)} (hv : v 0 = 1)
    (b j : Fin (k+1)) (x : Vec K m) :
    rect u (basis v b) * slot v j x = if b = j then rect u x else 0 := by
  cases b using Fin.cases <;> cases j using Fin.cases
  · simp [basis,slot,rect_head u hv]
  · simp [basis,slot,rect_tail u hv,Ne.symm (Fin.succ_ne_zero _)]
  · rename_i b; ext i l; simp [basis,slot,rect,headMap,headInput,Matrix.mul_apply,Pi.single_apply,Ne.symm (Fin.succ_ne_zero b)]
  · simp [basis,slot,rect_pick,MMField.row,Pi.single_apply,apply_ite (rect u),eq_comm]
    split <;> simp_all [rect]
    rfl

theorem slots_sum (v : Vec K (k+1)) (x : Fin k → Vec K m) :
    ∑ j : Fin (k+1), slot v j (Fin.cases 0 x j) = tailMap v x := by
  rw [Fin.sum_univ_succ]
  simp only [slot,Fin.cases_zero,Fin.cases_succ,map_zero,zero_add,LinearMap.comp_apply,← map_sum]
  congr 1
  funext i
  simp [MMField.row,Finset.sum_apply,Pi.single_apply]

end Normalize

namespace Normal

theorem start_large (N : Normal K d k m r 3) (hk : 2 ≤ k)
    (hδ : r = (d+1+(k+1))*m + δ) :
    OnLarge K ((k+1)*(14*δ)) (fun x : Vec K m =>
      ∀ i j, N.D i * N.X (MMField.row (K:=K) j x) ∈ LinearMap.range N.X) := by
  have hj : finrank K N.J = finrank K (Vec K m) + δ := by
    have hh := N.dim
    rw [show finrank K (Vec K m) = m by simp [Vec]]
    simp only [Nat.add_mul,Nat.one_mul] at hh hδ
    omega
  have h := (N.core.three_small hk hj).2
  have hn : OnLarge K (14*δ) (fun x => x ∈ N.core.common) :=
    ⟨_,h,fun _ hx => hx⟩
  have he := OnLarge.many (ι := Fin k) (fun j => hn.pull
    (MMField.row j : Vec K m →ₗ[K] (Fin k → Vec K m)))
  rw [Fintype.card_fin] at he
  refine (he.relax (Nat.mul_le_mul_right _ (Nat.le_succ k))).mono ?_
  intro x hx i j
  have hf : N.F i (MMField.row (K:=K) j x) = 0 := N.core.zero_on i ⟨_,hx j⟩
  let z : ker N.W := ⟨N.D i * N.X (MMField.row (K:=K) j x),mem_ker.mpr (N.dx _ _)⟩
  have hz : z ∈ LinearMap.range N.xMap := (Submodule.Quotient.mk_eq_zero _).mp hf
  obtain ⟨y,hy⟩ := hz
  exact ⟨y,congrArg Subtype.val hy⟩

end Normal

def Scheme.table (S : Scheme K (d+1) (k+1) m r) (row : Fin 3 ↪ Fin (d+1))
    (col : Fin 2 ↪ Fin (k+1)) (hcol : ∀ i, col i ≠ 0)
    (u : Vec K (d+1)) (v : Vec K (k+1)) (hu : u 0 = 1) (hv : v 0 = 1)
    (hn : ∀ t, S.α (rect u v) t = 0 → ∀ x y, S.α (rect x y) t = 0) :
    Chart K (d+1) (k+1) m r := by
  let c := S.α (rect u v)
  let T := (LinearMap.mulLeft K c).comp S.β
  let D := fun a b => S.α (rect (basis u a) (basis v b)) / c
  let W := fun l => (out u l).comp S.W
  let X := fun j => T.comp (slot v j)
  have he (a b j x l) : W l (D a b * X j x) = if l = a ∧ b = j then x else 0 := by
    let A := rect (basis u a) (basis v b)
    have hh : D a b * X j x = S.α A * S.β (slot v j x) := by
      funext t
      change S.α A t / c t * (c t * S.β (slot v j x) t) = S.α A t * S.β (slot v j x) t
      by_cases h : c t = 0
      · simp [h,show S.α A t = 0 from hn t h _ _]
      · rw [← mul_assoc,div_mul_cancel₀ _ h]
    rw [hh]
    change out u l (S.W _) = _
    rw [S.eval,slot_eval _ hv]
    by_cases h : b = j <;> simp [h,out_rect hu]
  have hb (j x l) : W l (X j x) = if l = 0 ∧ j = 0 then x else 0 := by
    change out u l (S.W (S.α (rect u v) * S.β (slot v j x))) = _
    rw [S.eval]
    have ha := slot_eval u hv 0 j x
    rw [show basis v 0 = v by simp [basis]] at ha
    rw [ha]
    have h₀ : out u l (rect u x) = if l = 0 then x else 0 := by
      simpa [basis] using out_rect hu 0 l x
    by_cases hj : j = 0 <;> simp [hj,h₀,Ne.symm]
  exact ⟨D,X,W,he,hb,row,col,hcol⟩

theorem Scheme.chart [Infinite K] (S : Scheme K (d+1) (k+1) m r) (hd : 3 ≤ d) (hk : 2 ≤ k)
    (hδ : r = (d+1+(k+1))*m + δ) :
    ∃ C : Chart K (d+1) (k+1) m r, OnLarge K ((k+1)*(14*δ)) C.Start := by
  let e := Fin.castLEEmb hd
  let f := Fin.castLEEmb hk
  let row : Fin 3 ↪ Fin (d+1) := ⟨fun i => (e i).succ, (Fin.succ_injective _).comp e.injective⟩
  let col : Fin 2 ↪ Fin (k+1) := ⟨fun i => (f i).succ, (Fin.succ_injective _).comp f.injective⟩
  obtain ⟨u,v,hu,hv,hn⟩ := normalizer S
  obtain ⟨N,hX,hD⟩ := S.normalize_at e u v hu hv hn
  let C := S.table row col (fun _ => Fin.succ_ne_zero _) u v hu hv hn
  let c := S.α (rect u v)
  let T := (LinearMap.mulLeft K c).comp S.β
  let D := fun a b => S.α (rect (basis u a) (basis v b)) / c
  let X := fun j => T.comp (slot v j)
  have hle : LinearMap.range N.X ≤ LinearMap.range C.encode := by
    rintro _ ⟨x,rfl⟩
    refine ⟨Fin.cases 0 x,?_⟩
    rw [hX]
    change (∑ j, (X j).comp (LinearMap.proj j)) (Fin.cases 0 x) = T (tailMap v x)
    simp only [LinearMap.sum_apply,comp_apply,proj_apply,X,← map_sum,slots_sum]
  refine ⟨C,(N.start_large hk hδ).mono ?_⟩
  intro x hx i j hj
  cases j using Fin.cases with
  | zero => contradiction
  | succ j =>
    have h₁ : C.D (C.row i) 0 = N.D i := by
      rw [hD]
      change D (e i).succ 0 = _
      simp [D,basis,c]
    have h₂ : C.X j.succ x = N.X (MMField.row (K:=K) j x) := by
      rw [hX]
      change T (slot v j.succ x) = T (tailMap v _)
      simp [slot]
    rw [h₁,h₂]
    exact hle (hx i j)

end MMField
