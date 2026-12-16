module

public import MMField.Normalize
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

/-!
The quotient by the last k input rows. The auxiliary maps F,G,B,A arise
from commuting pointwise multipliers on the space of products.
-/
noncomputable section
namespace MMField
open Normalize

structure Normal (K : Type*) [Field K] (p k m r d : ℕ) where
  W : Vec K r →ₗ[K] Mat K (p+1) m
  π : Mat K (p+1) m →ₗ[K] (Fin d → Vec K m)
  X : (Fin k → Vec K m) →ₗ[K] Vec K r
  Y : Vec K m →ₗ[K] Vec K r
  D : Fin d → Vec K r
  E : Fin k → Vec K r
  onto : Function.Surjective W
  inj : Function.Injective X
  wx : ∀ x, W (X x) = 0
  dx : ∀ i x, W (D i * X x) = 0
  ex : ∀ j x, W (E j * X x) = W (Y (x j))
  py : ∀ z, π (W (Y z)) = 0
  dy : ∀ i z, π (W (D i * Y z)) = row (K:=K) i z

variable {K : Type*} [Field K] {p k m r d : ℕ}

theorem Scheme.normalize_all (S : Scheme K (p+1) (k+1) m r) (e : Fin d ↪ Fin p)
    (u : Vec K (p+1)) (v : Vec K (k+1)) (hu : u 0 = 1) (hv : v 0 = 1)
    (hn : ∀ t, S.α (rect u v) t = 0 → ∀ x y, S.α (rect x y) t = 0) :
    ∃ N : Normal K p k m r d,
      (∀ x, N.X x = S.α (rect u v) * S.β (tailMap v x)) ∧
      (∀ i, N.D i = S.α (rect (Pi.single (e i).succ 1) v) / S.α (rect u v)) ∧
      ∃ B : Fin d → Fin k → Vec K r, ∀ i j x, N.W (B i j * N.X x) = N.W (N.D i * N.Y (x j)) := by
  let c := S.α (rect u v)
  let T := (LinearMap.mulLeft K c).comp S.β
  let R := fun x y => S.α (rect x y) / c
  have hw (Z) : S.W (T Z) = rect u v * Z := S.eval _ _
  have act (x y Z) : S.W (R x y * T Z) = rect x y * Z := by
    rw [← S.eval]
    congr 1
    funext t
    change S.α (rect x y) t / c t * (c t * S.β Z t) = S.α (rect x y) t * S.β Z t
    by_cases h : c t = 0
    · simp [hn t h x y]
    · rw [← mul_assoc, div_mul_cancel₀ _ h]
  let X := T.comp (tailMap v)
  let Y := T.comp headMap
  let D := fun i => R (Pi.single (e i).succ 1) v
  let E := fun j : Fin k => R u (Pi.single j.succ 1)
  have he (j) (x : Fin k → Vec K m) : S.W (E j * X x) = rect u (x j) :=
    (act _ _ _).trans (rect_pick _ _ _ _)
  have hy (z : Vec K m) : S.W (Y z) = rect u z := (hw _).trans (rect_head _ hv _)
  refine ⟨⟨S.W,project u e,X,Y,D,E,S.W_surjective (Nat.succ_pos _),?_,?_,?_,?_,?_,?_⟩,fun _ => rfl,fun _ => rfl,?_⟩
  · intro x x' h
    funext j l
    have H := (he j x).symm.trans ((congrArg (fun z => S.W (E j * z)) h).trans (he j x'))
    simpa [rect,hu] using congrArg (fun M => M 0 l) H
  · exact fun x => (hw _).trans (rect_tail _ hv x)
  · exact fun i x => (act _ _ _).trans (rect_tail _ hv x)
  · exact fun j x => (he j x).trans (hy _).symm
  · intro z
    rw [hy, project_zero hu]
  · intro i z
    change project u e (S.W (R _ _ * T _)) = _
    rw [act, rect_head _ hv, project_pick]
  · refine ⟨fun i j => R (Pi.single (e i).succ 1) (Pi.single j.succ 1),?_⟩
    intro i j x
    change S.W (R _ _ * T _) = S.W (R _ _ * T _)
    rw [act,act,rect_pick,rect_head _ hv]

theorem Scheme.normalize_at (S : Scheme K (p+1) (k+1) m r) (e : Fin d ↪ Fin p)
    (u : Vec K (p+1)) (v : Vec K (k+1)) (hu : u 0 = 1) (hv : v 0 = 1)
    (hn : ∀ t, S.α (rect u v) t = 0 → ∀ x y, S.α (rect x y) t = 0) :
    ∃ N : Normal K p k m r d,
      (∀ x, N.X x = S.α (rect u v) * S.β (tailMap v x)) ∧
      ∀ i, N.D i = S.α (rect (Pi.single (e i).succ 1) v) / S.α (rect u v) := by
  obtain ⟨N,hX,hD,_⟩ := S.normalize_all e u v hu hv hn
  exact ⟨N,hX,hD⟩

theorem Scheme.normalize [Infinite K] (S : Scheme K (p+1) (k+1) m r) (e : Fin d ↪ Fin p) :
    Nonempty (Normal K p k m r d) := by
  obtain ⟨u,v,hu,hv,hn⟩ := normalizer S
  obtain ⟨N,_,_⟩ := S.normalize_at e u v hu hv hn
  exact ⟨N⟩

namespace Normal
open LinearMap Module
variable (N : Normal K p k m r d)

def xMap := N.X.codRestrict (ker N.W) (fun x => mem_ker.mpr (N.wx x))

abbrev J := (ker N.W) ⧸ (LinearMap.range N.xMap)

theorem dim : finrank K N.J + k*m + (p+1)*m = r := by
  have h := (LinearMap.range N.xMap).finrank_quotient_add_finrank
  have hX : Function.Injective N.xMap := fun _ _ he => N.inj (congrArg Subtype.val he)
  rw [LinearMap.finrank_range_of_inj hX] at h
  have hW := N.W.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr N.onto, finrank_top] at hW
  have hm : finrank K (Fin k → Vec K m) = k*m := by simp [Vec,finrank_pi_fintype]
  rw [hm] at h
  simp only [Mat,Vec,finrank_matrix,finrank_pi,Fintype.card_fin,finrank_self,mul_one] at hW
  exact (congrArg (fun t => t + (p+1)*m) h).trans ((Nat.add_comm _ _).trans hW)

def F (i : Fin d) : (Fin k → Vec K m) →ₗ[K] N.J :=
  (LinearMap.range N.xMap).mkQ.comp
    (((LinearMap.mulLeft K (N.D i)).comp N.X).codRestrict (ker N.W)
      fun x => mem_ker.mpr (N.dx i x))

def G (j : Fin k) : (Fin k → Vec K m) →ₗ[K] N.J :=
  (LinearMap.range N.xMap).mkQ.comp
    ((N.Y.comp (LinearMap.proj j) - (LinearMap.mulLeft K (N.E j)).comp N.X).codRestrict
      (ker N.W) fun x => by
        apply mem_ker.mpr
        change N.W (N.Y (x j) - N.E j * N.X x) = 0
        rw [map_sub,N.ex,sub_self])

def descend (z : Vec K r) (hz : ∀ x, N.π (N.W (z * N.X x)) = 0) :
    N.J →ₗ[K] (Fin d → Vec K m) :=
  (LinearMap.range N.xMap).liftQ
    ((N.π.comp (N.W.comp (LinearMap.mulLeft K z))).domRestrict (ker N.W))
    (by rintro _ ⟨x,rfl⟩; exact mem_ker.mpr (hz x))

def B (i : Fin d) := N.descend (N.D i) fun x => by rw [N.dx,map_zero]
def A (j : Fin k) := N.descend (N.E j) fun x => by rw [N.ex,N.py]

def core : Core K (Vec K m) N.J d k where
  F := N.F
  G := N.G
  B := N.B
  A := N.A
  cross i j x := by
    change N.π (N.W (N.D i * (N.D j * N.X x))) = N.π (N.W (N.D j * (N.D i * N.X x)))
    rw [mul_left_comm]
  split i j x := by
    change N.π (N.W (N.E j * (N.D i * N.X x))) +
      N.π (N.W (N.D i * (N.Y (x j) - N.E j * N.X x))) = _
    rw [mul_left_comm (N.E j), mul_sub, map_sub, map_sub, N.dy, add_sub_cancel]

end Normal
end MMField
