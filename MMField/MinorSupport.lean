module

public import MMField.FullDecoder

@[expose] public section

/-! Estimate the initial loss of dimension by the part of the input
supported where a single two-row minor vanishes. No generic choice
of the positive row is required. -/

noncomputable section
namespace MMField.Pencil
open LinearMap Module Submodule
variable {K : Type*} [Field K] {r m δ : ℕ} (C : Pencil K 3 m r)

abbrev Pair (K : Type*) (m : ℕ) := Vec K m × Vec K m
def join := C.Y.coprod C.X
def supportMap (i) := (LinearMap.mulLeft K (C.minor i)).comp C.join
abbrev off (i) := ker (C.supportMap i)
abbrev rho (i) := finrank K (C.off i)

theorem join_apply (x : Pair K m) : C.join x = C.Y x.1 + C.X x.2 := rfl
theorem join_read (x : Pair K m) : C.W (C.join x) = row (K:=K) 0 x.1 := by
  rw [join_apply,map_add,C.wy,C.wx,add_zero]

theorem join_inj : Function.Injective C.join := by
  intro x y he
  have ha : x.1 = y.1 := by simpa [C.join_read,row] using congrArg (fun z => C.W z 0) he
  rw [join_apply,join_apply,ha] at he
  exact Prod.ext ha (C.inj (add_left_cancel he))

def projected := (LinearMap.range C.full).mkQ.comp
    ((C.W.comp (LinearMap.mulLeft K C.E)).domRestrict (ker C.W))

theorem projected_onto : Function.Surjective C.projected := by
  let L := (LinearMap.range C.full).mkQ
  have hr (i : Fin 4) (x : Vec K m) : L (row (K:=K) i x) ∈ LinearMap.range C.projected := by
    cases i using Fin.cases with
    | zero =>
      refine ⟨⟨_,mem_ker.mpr (C.wx x)⟩,?_⟩
      exact congrArg L (C.ex x)
    | succ i =>
      refine ⟨⟨_,mem_ker.mpr (C.dx i x)⟩,?_⟩
      have hg : C.W (C.G x) = 0 := by rw [G_apply,map_sub,C.wy,C.ex,sub_self]
      have he := C.full_mem i hg
      rw [G_apply,mul_sub,mul_left_comm (C.D i) C.E,map_sub,C.dy] at he
      change L (C.W (C.E*(C.D i*C.X x))) = _
      symm
      rw [← sub_eq_zero,← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr he
  intro u
  obtain ⟨z,rfl⟩ := (LinearMap.range C.full).mkQ_surjective u
  change L z ∈ LinearMap.range C.projected
  have hz : ∑ i, row (K:=K) i (z i) = z := by
    funext j
    simp [Finset.sum_apply,row,Pi.single_apply]
  rw [← hz,map_sum]
  exact Submodule.sum_mem _ (fun i _ => hr _ _)

theorem projected_dim (hδ : r = 6*m+δ) :
    finrank K (ker C.projected) + 2*m ≤ 3*finrank K C.N + 22*δ := by
  have h := C.projected.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr C.projected_onto,finrank_top,C.kdim hδ] at h
  have he := (LinearMap.range C.full).finrank_quotient_add_finrank
  rw [show finrank K (Out K m) = 4*m by simp [Out,Vec,finrank_pi_fintype]] at he
  have hh := C.full_bound hδ
  omega

theorem minor_join (i) (v : Pair K m) :
    C.W (C.minor i*C.join v) ∈ LinearMap.range C.full := by
  have h : C.W (C.G v.2 - C.E*C.Y v.1) = 0 := by
    rw [G_apply,map_sub,map_sub,C.wy,C.ex,C.ey,sub_self,sub_self]
  have he := C.full_mem i h
  rw [G_apply,mul_sub,mul_sub,map_sub,map_sub,C.dy] at he
  rw [minor,join_apply,sub_mul,mul_add,map_sub,map_add,C.by_zero,C.bx,zero_add,mul_assoc,
    mul_add,mul_add,mul_left_comm C.E (C.D i),mul_left_comm C.E (C.D i),map_add]
  rwa [add_comm (C.W _) (C.W _),← sub_sub]

def back := (LinearMap.mulLeft K C.E).comp C.join - C.Y.comp (LinearMap.snd K _ _)

theorem back_apply (v : Pair K m) : C.back v = C.E*C.join v - C.Y v.2 := rfl

theorem back_large (hδ : r = 6*m+δ) :
    OnLarge K (m+δ) (fun v => C.back v ∈ LinearMap.range C.X) := by
  have he : LinearMap.range C.back ≤ ker C.W := by
    rintro _ ⟨v,rfl⟩
    rw [mem_ker,back_apply,join_apply,mul_add,map_sub,map_add,C.ey,C.ex,C.wy,zero_add,sub_self]
  have hi : LinearMap.range C.X ≤ ker C.W := by
    rintro _ ⟨x,rfl⟩
    exact mem_ker.mpr (C.wx _)
  apply OnLarge.into C.back he hi
  rw [C.kdim hδ,LinearMap.finrank_range_of_inj C.inj,show finrank K (Vec K m) = m by simp [Vec]]
  omega

theorem back_mem (i) {v} (h : C.back v ∈ LinearMap.range C.X) :
    C.supportMap i v ∈ (ker C.projected).map (ker C.W).subtype := by
  obtain ⟨x,hx⟩ := h
  have he : C.E*C.join v = C.join (v.2,x) := by
    rw [back_apply] at hx
    rw [join_apply (x:=(v.2,x))]
    exact sub_eq_iff_eq_add'.mp hx.symm
  have hz : C.W (C.minor i*C.join v) = 0 := by
    rw [minor,sub_mul,mul_assoc,mul_left_comm C.E,he,map_sub,join_apply,join_apply,
      mul_add,mul_add,map_add,map_add,C.by_zero,C.bx,C.dy,C.dx,zero_add,add_zero,sub_self]
  refine ⟨⟨_,mem_ker.mpr hz⟩,mem_ker.mpr ?_,rfl⟩
  change (LinearMap.range C.full).mkQ (C.W (C.E*(C.minor i*C.join v))) = 0
  rw [mul_left_comm,he,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact C.minor_join _ _

theorem initial_bound (hδ : r = 6*m+δ) (i) :
    3*m ≤ 3*finrank K C.N + C.rho i + 23*δ := by
  obtain ⟨U,hu,h⟩ := C.back_large hδ
  have hi : U.map (C.supportMap i) ≤ (ker C.projected).map (ker C.W).subtype := by
    rintro _ ⟨v,hv,rfl⟩
    exact C.back_mem i (h v hv)
  have he := finrank_mono hi
  rw [Submodule.finrank_map_subtype_eq] at he
  have hh := Growth.rank_restrict (C.supportMap i) U
  have ha : finrank K (U ⊓ C.off i : Submodule K (Pair K m)) ≤ C.rho i := finrank_mono inf_le_right
  have hb := C.projected_dim hδ
  rw [show finrank K (Pair K m) = m+m by simp [Pair,Vec,finrank_prod]] at hu
  have ht := hh.ge.trans (Nat.add_le_add he ha)
  omega

end MMField.Pencil
