module

public import MMField.MinorSupport

@[expose] public section

/-! Extract exact trajectories on a subspace from the earlier
three-direction result. No derivative in the shift parameter is used. -/

noncomputable section
namespace MMField.Pencil
open LinearMap Module Submodule
variable {K : Type*} [Field K] {r m δ : ℕ} (C : Pencil K 3 m r)

def fixedX := C.normal.X.comp C.N.subtype

theorem fixedX_apply (x : C.N) : C.fixedX x = C.X (x.val 0) := rfl

theorem fixedX_inj : Function.Injective C.fixedX := C.normal.inj.comp Subtype.val_injective

structure Motion (C : Pencil K 3 m r) (δ : ℕ) (i : Fin 3) where
  T : Module.End K C.N
  Y : C.N →ₗ[K] Vec K r
  P : C.N →ₗ[K] Vec K r
  shape : ∀ x, ∃ y, Y x = C.Y (x.val 0) - C.X y
  dy : ∀ x, C.D i * Y x = Y (T x) + P x
  read : ∀ x, C.W (P x) i.succ = x.val 0
  step : OnLarge K (12510*δ) (fun x =>
    C.D i*C.fixedX x = C.fixedX (T x) ∧ C.D i*P x = P (T x))

theorem motion (hδ : r = 6*m+δ) (i) : Nonempty (C.Motion δ i) := by
  obtain ⟨R,hr,hp⟩ := diagonal_retraction C.fixedX C.fixedX_inj
  let L : Four K m r δ := ⟨C.normal,C.B,R,C.jdim hδ,
    fun j x => congrArg Matrix.of ((C.bx j (x 0)).trans (C.dy j (x 0)).symm),hr,hp⟩
  obtain ⟨v,hv,he⟩ := L.centered
  refine ⟨⟨L.T i,L.second v,L.P v i,fun x => ⟨v x 0,rfl⟩,?_,?_,?_⟩⟩
  · intro x
    exact (sub_eq_iff_eq_add'.mp (L.P_apply v i x).symm)
  · intro x
    have hh := congrFun (L.P_read v i x) i
    rw [row,LinearMap.single_apply,Pi.single_eq_same] at hh
    exact hh
  · have hh := (he.inter (he.pull (L.T i))).inter (L.good_large.pull (L.coeff i))
    refine (hh.relax (by omega : 6174*δ+6174*δ+54*δ ≤ 12510*δ)).mono ?_
    intro x hx
    exact ⟨hx.1.1.1 i,L.P_action v hv hx.1.1 i hx.1.2 i hx.2⟩

theorem active (i : Fin 3) {x y : Vec K m}
    (h : C.D i*C.X x = C.X y) (hz : C.minor i*C.X x = 0) : x = 0 := by
  rw [minor,sub_mul,mul_assoc,h,sub_eq_zero] at hz
  have he := congrArg C.W hz
  rw [C.bx,C.ex] at he
  simpa [row] using congrFun he i.succ

def readPower (i : Fin 3) (j : ℕ) : Vec K r →ₗ[K] Vec K m :=
  (LinearMap.proj i.succ).comp (C.W.comp (LinearMap.mulLeft K (C.D i ^ j)))

theorem readPower_apply (i j x) : C.readPower i j x = C.W (C.D i ^ j * x) i.succ := rfl

namespace Motion
variable {C} {i : Fin 3} (M : C.Motion δ i)

theorem read_Y (x) : C.W (M.Y x) = row (K:=K) 0 (x.val 0) := by
  obtain ⟨y,hy⟩ := M.shape x
  rw [hy,map_sub,C.wy,C.wx,sub_zero]

def Track (l : ℕ) (x : C.N) := ∀ j : ℕ, j < l →
    C.D i * C.fixedX ((M.T^j) x) = C.fixedX (M.T ((M.T^j) x)) ∧
    C.D i * M.P ((M.T^j) x) = M.P (M.T ((M.T^j) x))

theorem track (l : ℕ) : OnLarge K (l*(12510*δ)) (M.Track l) := by
  have h := OnLarge.many (fun j : Fin l => M.step.pull (M.T^j.val))
  rw [Fintype.card_fin] at h
  exact h.mono (fun _ hx j hj => hx ⟨j,hj⟩)

theorem iterX {l x} (h : M.Track l x) (j : ℕ) (hj : j ≤ l) :
    C.D i ^ j * C.fixedX x = C.fixedX ((M.T^j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,ih (by omega),(h j hj).1,pow_succ',Module.End.mul_apply]

theorem iterY {l x} (h : M.Track l x) (j : ℕ) (hj : j < l) :
    C.D i ^ (j+1) * M.Y x = M.Y ((M.T^(j+1)) x) + (j+1) • M.P ((M.T^j) x) := by
  induction j with
  | zero => simp [M.dy]
  | succ j ih =>
    rw [pow_succ' (C.D i),mul_assoc,ih (by omega),mul_add,M.dy,mul_smul_comm,
      (h j (by omega)).2,pow_succ' M.T (j+1),Module.End.mul_apply,
      ← Module.End.mul_apply M.T (M.T^j),← pow_succ' M.T j,add_assoc]
    rw [add_smul (j+1) 1,one_smul,add_comm (M.P _)]

theorem output {l x y} (hx : M.Track l x) (hy : M.Track l y) (j : ℕ) (hj : j < l) :
    C.readPower i (j+1) (M.Y x + C.fixedX y) = (j+1) • (((M.T^j) x).val 0) := by
  rw [readPower_apply,mul_add,M.iterX hy _ hj,M.iterY hx j hj,map_add,map_add,
    map_nsmul,M.read_Y,fixedX_apply,C.wx]
  simp [row,M.read]

end Motion
end MMField.Pencil
