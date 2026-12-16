module

public import MMField.PencilTable

@[expose] public section

/-! Apply the abstract growth estimate to the full family of
directions. The remaining hypothesis is a bound for one diagonal
in each translated pencil. -/

noncomputable section
namespace MMField.Pencil.Frame
open LinearMap Module Submodule
variable {K : Type*} [Field K] {d m r δ b n : ℕ} {C : Pencil K d m r} (f : C.Frame b)

def pair (A B : Vec K m →ₗ[K] Vec K r) : Vec K m →ₗ[K] (Bool × Fin r → K) :=
  LinearMap.pi fun a => (LinearMap.proj a.2).comp (if a.1 then B else A)

theorem left (A B : Vec K m →ₗ[K] Vec K r) x t : pair A B x (false,t) = A x t := rfl
theorem right (A B : Vec K m →ₗ[K] Vec K r) x t : pair A B x (true,t) = B x t := rfl

def point (C : Pencil K d m r) (t : Fin r) (u : Dir d) := diag C u t

def jets : Vec K m →ₗ[K] Jets.Space K (Fin r) (Dir d) (Bool × Fin r) :=
  f.Q.prod ((pair C.X f.H).prod (LinearMap.pi fun u => pair (f.firstCol u) (f.secondCol u)))

theorem jets_joint (x : Dir d → Vec K m) (h : ∀ a, ∑ i, (f.jets (x i)).2.2 i a = 0) : x = 0 := by
  apply f.joint x
  · funext t
    rw [Finset.sum_apply]
    exact h (false,t)
  · funext t
    rw [Finset.sum_apply]
    exact h (true,t)

def error (u : Dir d) := Jets.errorMap (point C) Prod.snd f.jets f.op u

theorem error_bound (u : Dir d) :
    finrank K (LinearMap.range (f.error u)) ≤ 50000*((d+1)*2)*b := by
  apply OnLarge.rank_le
  have he := ((f.base u).inter (f.input u)).inter (OnLarge.many (f.both u))
  rw [dir_card] at he
  refine (he.relax ?_).mono ?_
  · nlinarith only [Nat.zero_le (d*b), Nat.zero_le b]
  intro x hx
  apply sub_eq_zero.mpr
  apply Prod.ext
  · exact hx.1.1
  apply Prod.ext
  · funext a
    rcases a with ⟨_|_,t⟩
    · exact congrFun hx.1.2.1 t
    · exact congrFun hx.1.2.2 t
  · funext v a
    rcases a with ⟨_|_,t⟩
    · exact congrFun (hx.2 v).1 t
    · exact congrFun (hx.2 v).2 t

include f in
theorem budget [IsAlgClosed K] (hsize : r < (n+1)^(d+d+1)) :
    m ≤ 50000*((d+1)*2)^4*n*b := by
  have he := Jets.growth_of_maps (point C) Prod.snd (n:=n)
    (by rw [Fintype.card_fin,dir_card]; exact hsize) f.jets f.op
    (fun _ _ h => f.Q_inj h) f.jets_joint
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun u _ => f.error_bound u
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ha
  have hh := he.trans (Nat.mul_le_mul_left _ ha)
  rw [dir_card,show finrank K (Vec K m) = m by simp [Vec]] at hh
  exact hh.trans (by
    nlinarith only [Nat.zero_le (d^4*n*b),Nat.zero_le (d^3*n*b),Nat.zero_le (d^2*n*b),
      Nat.zero_le (d*n*b),Nat.zero_le (n*b)])

end MMField.Pencil.Frame

namespace MMField
variable {K : Type*} [Field K] {d p m r δ b n : ℕ}

theorem Pencil.budget [IsAlgClosed K] (C : Pencil K d m r)
    (hd : 3 ≤ d) (hδ : r = (d+1+2)*m+δ) (hb : δ ≤ b) (h : C.Thin b)
    (hsize : r < (n+1)^((d+1)*2-1)) : m ≤ 50000*((d+1)*2)^4*n*b := by
  obtain ⟨f⟩ := C.frame hd hδ hb h
  rw [show (d+1)*2-1=d+d+1 by omega] at hsize
  exact f.budget hsize

theorem rank_full_many (K : Type*) [Field K] (hp : 5 ≤ p)
    (hsize : rank K p 2 m < (n+1)^(p*2-1)) :
    m ≤ 100000*(p*2)^4*n*(rank K p 2 m-(p+2)*m) := by
  obtain ⟨d,rfl⟩ : ∃ d, p = d+1 := ⟨p-1,by omega⟩
  have hb := rank_baseline K (by omega : 2 ≤ d+1) (by decide : 2 ≤ 2) (by omega) m
  obtain ⟨S⟩ := ((optimal K (d+1) 2 m).baseChange (algebraMap K (AlgebraicClosure K))).scheme
  obtain ⟨C⟩ := S.pencil (d:=d)
  have he := C.budget (by omega) (Nat.add_sub_of_le hb).symm (b:=2*(rank K (d+1) 2 m-(d+1+2)*m)) (by omega)
    (C.thin_of_shift (fun s hs => (C.shift s hs).small_many (by omega) (Nat.add_sub_of_le hb).symm))
    hsize
  exact he.trans (le_of_eq (by ring))

end MMField
