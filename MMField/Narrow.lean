module

public import MMField.SingleDirection
public import MMField.JetGrowth

@[expose] public section

/-! A choice of pivot coordinates for a two-column input. Subtracting
a multiple of X from the other input leaves every first-column readout
unchanged and makes the second input vanish at all pivots. -/

noncomputable section
namespace MMField
open Module LinearMap Submodule

variable {K : Type*} [Field K] {d m r δ : ℕ}

theorem diagonal_retraction {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (X : V →ₗ[K] Vec K r) (hi : Function.Injective X) :
    ∃ R : Vec K r →ₗ[K] V, (∀ x, R (X x) = x) ∧
      ∀ a y, R (a*y) = R (a*X (R y)) := by
  let f := fun i => (LinearMap.proj i).comp X
  have hs : ∀ x, (∀ i, f i x = 0) → x = 0 :=
    fun x hx => hi ((funext hx : X x = 0).trans (map_zero X).symm)
  obtain ⟨z,hz⟩ := samples f hs rfl
  let L : Vec K r →ₗ[K] Vec K (finrank K V) := LinearMap.pi fun i => LinearMap.proj (z i)
  let A := LinearEquiv.ofBijective (L.comp X) hz
  let R := A.symm.toLinearMap.comp L
  refine ⟨R,fun x => A.symm_apply_apply x,?_⟩
  intro a y
  have h : L (X (R y)) = L y := A.apply_symm_apply (L y)
  apply congrArg A.symm
  funext i
  exact congrArg (a (z i) * ·) (congrFun h.symm i)

structure Narrow (K : Type*) [Field K] (d m r δ : ℕ) where
  W : Vec K r →ₗ[K] Mat K (d+1) m
  π : Mat K (d+1) m →ₗ[K] (Fin d → Vec K m)
  X : Vec K m →ₗ[K] Vec K r
  Y : Vec K m →ₗ[K] Vec K r
  R : Vec K r →ₗ[K] Vec K m
  D : Fin d → Vec K r
  E : Vec K r
  B : Fin d → Vec K r
  dim : finrank K (ker W) = 2*m+δ
  rx : ∀ x, R (X x) = x
  ry : ∀ x, R (Y x) = 0
  pivot : ∀ a y, R (a*y) = R (a*X (R y))
  wx : ∀ x, W (X x) = 0
  dx : ∀ i x, W (D i * X x) = 0
  ex : ∀ x, W (E * X x) = W (Y x)
  bx : ∀ i x, W (B i * X x) = W (D i * Y x)
  py : ∀ x, π (W (Y x)) = 0
  dy : ∀ i x, π (W (D i * Y x)) = row (K:=K) i x
  near : ∀ i, OnLarge K (2*δ) (fun x => D i * X x = X (R (D i * X x)))

namespace Normal
variable (N : Normal K d 1 m r d)

def one := N.X.comp (row 0)

theorem one_inj : Function.Injective N.one := by
  intro x y he
  have h : row (K:=K) (0 : Fin 1) x = row (K:=K) (0 : Fin 1) y := N.inj he
  simpa [row] using congrFun h 0

theorem one_near (hd : 4 ≤ d) (hj : finrank K N.J = finrank K (Vec K m) + δ)
    (R : Vec K r →ₗ[K] Vec K m) (hr : ∀ x, R (N.one x) = x) (i : Fin d) :
    OnLarge K (2*δ) (fun x => N.D i * N.one x = N.one (R (N.D i * N.one x))) := by
  have hh : (d-2)*finrank K (LinearMap.range (N.F i)) ≤ d*δ :=
    N.core.single_direction hd 0 hj i
  have hb : finrank K (LinearMap.range (N.F i)) ≤ 2*δ := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < d-2)
    rw [← Nat.mul_assoc]
    exact hh.trans (Nat.mul_le_mul_right δ (by omega))
  have hk : OnLarge K (2*δ) (fun x => x ∈ ker (N.F i)) := by
    refine ⟨_,?_,fun _ hx => hx⟩
    have := (N.F i).finrank_range_add_finrank_ker
    omega
  refine (hk.pull (row 0)).mono ?_
  intro x hx
  let z : ker N.W := ⟨N.D i * N.one x,mem_ker.mpr (N.dx i (row (K:=K) 0 x))⟩
  have hz : z ∈ LinearMap.range N.xMap := (Submodule.Quotient.mk_eq_zero _).mp (mem_ker.mp hx)
  obtain ⟨y,hy⟩ := hz
  have he : N.one (y 0) = N.D i * N.one x := by
    have h : row (K:=K) (0:Fin 1) (y 0) = y := by
      funext j
      rw [show j = 0 by omega]
      simp [row]
    exact (congrArg N.X h).trans (congrArg Subtype.val hy)
  rw [← he,hr]

theorem narrow (hd : 4 ≤ d) (hδ : r = (d+1+2)*m+δ)
    (B : Fin d → Vec K r) (hb : ∀ i x, N.W (B i * N.one x) = N.W (N.D i * N.Y x)) :
    Nonempty (Narrow K d m r δ) := by
  obtain ⟨R,hr,hp⟩ := diagonal_retraction N.one N.one_inj
  let Y := N.Y - N.one.comp (R.comp N.Y)
  have he (x) : N.W (Y x) = N.W (N.Y x) := by
    simp only [Y,one,LinearMap.sub_apply,comp_apply,map_sub,N.wx,sub_zero]
  have hf (i x) : N.W (N.D i * Y x) = N.W (N.D i * N.Y x) := by
    simp only [Y,one,LinearMap.sub_apply,comp_apply,mul_sub,map_sub,N.dx,sub_zero]
  have hj : finrank K N.J = finrank K (Vec K m) + δ := by
    have := N.dim
    rw [show finrank K (Vec K m) = m by simp [Vec]]
    rw [Nat.add_mul] at hδ
    omega
  refine ⟨⟨N.W,N.π,N.one,Y,R,N.D,N.E 0,B,?_,hr,?_,hp,fun x => N.wx _,
    fun i x => N.dx _ _,?_,fun i x => (hb i x).trans (hf i x).symm,
    fun x => (congrArg N.π (he x)).trans (N.py x),
    fun i x => (congrArg N.π (hf i x)).trans (N.dy i x),N.one_near hd hj R hr⟩⟩
  · have hh := N.W.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr N.onto,finrank_top] at hh
    simp only [Mat,Vec,finrank_matrix,finrank_pi,Fintype.card_fin,finrank_self,mul_one] at hh
    rw [Nat.add_mul] at hδ
    apply Nat.add_left_cancel (n:=(d+1)*m)
    exact hh.trans (hδ.trans (Nat.add_assoc _ _ _))
  · intro x
    simp [Y,hr]
  · intro x
    rw [he]
    simpa [one,row] using N.ex 0 (row (K:=K) 0 x)

end Normal

theorem Scheme.narrow [Infinite K] (S : Scheme K (d+1) 2 m r)
    (hd : 4 ≤ d) (hδ : r = (d+1+2)*m+δ) : Nonempty (Narrow K d m r δ) := by
  obtain ⟨u,v,hu,hv,hn⟩ := Normalize.normalizer (k:=1) S
  obtain ⟨N,_,_,B,hB⟩ := S.normalize_all (k:=1) (Function.Embedding.refl (Fin d)) u v hu hv hn
  refine N.narrow hd hδ (fun i => B i 0) ?_
  intro i x
  simpa [Normal.one,row] using hB i 0 (row (K:=K) 0 x)

end MMField
