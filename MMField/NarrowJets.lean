module

public import MMField.NarrowFill

@[expose] public section

/-! The pivot condition determines the entire error on Y.
Removing the pivot coordinates of a diagonal multiple of X produces
an operator that intertwines all the first-column diagonals up to a
controlled loss. -/

noncomputable section
namespace MMField.Narrow
open Module LinearMap Submodule
variable {K : Type*} [Field K] {d m r δ n : ℕ} (C : Narrow K d m r δ)

def center := (LinearMap.id : Module.End K (Vec K r)) - C.X.comp C.R

theorem center_apply (v) : C.center v = v - C.X (C.R v) := rfl

theorem center_X (x) : C.center (C.X x) = 0 := by rw [center_apply,C.rx,sub_self]

theorem center_Y (a x) : C.center (a*C.Y x) = a*C.Y x := by
  rw [center_apply,C.pivot,C.ry,map_zero,mul_zero,map_zero,map_zero,sub_zero]

def minor (i : Fin d) := C.B i - C.E*C.D i
def coeff (i : Fin d) := C.R.comp ((LinearMap.mulLeft K (C.minor i)).comp C.X)

def P (i : Fin d) := (LinearMap.mulLeft K (C.D i)).comp C.Y - C.Y.comp (C.T i)

theorem P_apply (i x) : C.P i x = C.D i*C.Y x - C.Y (C.T i x) := rfl

theorem P_read (i x) : C.read (C.P i x) = row (K:=K) i x := by
  rw [P_apply,read,comp_apply,map_sub,map_sub,C.dy,C.py,sub_zero]

theorem P_center {x} (hd : 4 ≤ d) (hx : C.Filled x) (i) :
    C.P i x = C.center (C.minor i * C.X x) := by
  obtain ⟨z,hz⟩ := C.diff_eq hd hx i
  have he : C.P i x = C.minor i * C.X x + C.X z := by
    rw [diff_apply,G_apply] at hz
    rw [P_apply,minor,sub_mul,mul_assoc,hx.1 i,sub_eq_iff_eq_add.mp hz]
    abel
  have h : C.center (C.P i x) = C.P i x := by
    rw [P_apply,map_sub,C.center_Y]
    rw [center_apply,C.ry,map_zero,sub_zero]
  rw [← h,he,map_add,C.center_X,add_zero]

theorem P_action {x} (hd : 4 ≤ d) (hx : C.Filled x) (i)
    (ht : C.Filled (C.T i x)) (j) (hu : C.Good (C.coeff j x)) :
    C.D i * C.P j x = C.P j (C.T i x) := by
  rw [C.P_center hd hx,C.P_center hd ht,center_apply,center_apply,mul_sub]
  have he : C.D i * C.X (C.R (C.minor j * C.X x)) =
      C.X (C.R (C.D i * (C.minor j * C.X x))) := by
    rw [C.pivot (C.D i) (C.minor j * C.X x)]
    exact hu i
  rw [he,mul_left_comm (C.D i),hx.1 i]

def point (t : Fin r) (i : Fin d) := C.D i t

def jets : Vec K m →ₗ[K] Jets.Space K (Fin r) (Fin d) (Fin r) :=
  C.X.prod (C.Y.prod (LinearMap.pi C.P))

theorem first : Function.Injective fun v => (C.jets v).1 := by
  intro x y he
  exact (C.rx x).symm.trans ((congrArg C.R he).trans (C.rx y))

theorem joint (x : Fin d → Vec K m)
    (h : ∀ a, ∑ i, (C.jets (x i)).2.2 i a = 0) : x = 0 := by
  have he : ∑ i, C.P i (x i) = 0 := by
    funext a
    rw [Finset.sum_apply]
    exact h a
  have hh := congrArg C.read he
  funext j
  simpa [map_sum,C.P_read,Finset.sum_apply,row,Pi.single_apply] using congrFun hh j

def error (i : Fin d) := Jets.errorMap C.point (fun a => a) C.jets C.T i

theorem error_bound (hd : 4 ≤ d) (i) :
    finrank K (LinearMap.range (C.error i)) ≤ 8*d^2*δ := by
  have hh := (C.filled_large hd).inter ((C.filled_large hd).pull (C.T i))
  have hg := OnLarge.many (fun j => C.good_large.pull (C.coeff j))
  rw [Fintype.card_fin] at hg
  have hb : cost d δ + cost d δ + d*(d*(2*δ)) ≤ 8*d^2*δ := by
    unfold cost
    have h : 6*d ≤ 2*d^2 := by nlinarith
    nlinarith only [Nat.mul_le_mul_right δ h]
  apply OnLarge.rank_le
  refine ((hh.inter hg).relax hb).mono ?_
  intro x hx
  apply sub_eq_zero.mpr
  apply Prod.ext
  · exact hx.1.1.1 i
  apply Prod.ext
  · change C.D i * C.Y x - C.P i x = C.Y (C.T i x)
    rw [P_apply,sub_sub_cancel]
  · funext j
    exact C.P_action hd hx.1.1 i hx.1.2 j (hx.2 j)

include C in
theorem budget [IsAlgClosed K] (hd : 4 ≤ d) (hsize : r < (n+1)^d) :
    m ≤ 16*d^5*n*δ := by
  have he := Jets.growth_of_maps C.point (fun a => a)
    (n := n) (by rw [Fintype.card_fin,Fintype.card_fin]; exact hsize)
    C.jets C.T C.first C.joint
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ => C.error_bound hd i
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ha
  have hh := he.trans (Nat.mul_le_mul_left _ ha)
  rw [Fintype.card_fin,show finrank K (Vec K m) = m by simp [Vec]] at hh
  have ht := Nat.mul_le_mul_right (d*n*(d*(8*d^2*δ))) (show d+2 ≤ 2*d by omega)
  exact hh.trans (by nlinarith only [ht])

end MMField.Narrow
