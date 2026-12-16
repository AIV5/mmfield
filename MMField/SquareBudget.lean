module

public import MMField.SquareFull
public import MMField.PowerBudget

@[expose] public section

/-! Apply the jet estimate on the smaller parameter space and
absorb the loss from passing to this space in the general constant. -/

noncomputable section
namespace MMField
open Module LinearMap

variable {K : Type*} [Field K] {m r δ n : ℕ}

namespace Chart
variable (C : Chart K 3 3 m r)

theorem sub_error_bound (hδ : r = 6*m+δ)
    (g : Vec K m →ₗ[K] C.S) (hg : ∀ y ∈ C.S, (g y).val = y) (u : Dir 3 3) :
    finrank K (LinearMap.range (Jets.errorMap C.point (Prod.snd : Fin 3 × Fin r → Fin r)
      (C.jets.comp C.S.subtype)
      (fun v => g.comp ((C.T v.val.1 v.val.2).comp C.S.subtype)) u)) ≤ 10876*δ := by
  apply OnLarge.rank_le
  have he := (C.square_complete hδ).inter ((C.stable_ready hδ).pull
    (g.comp ((C.T u.val.1 u.val.2).comp C.S.subtype)))
  refine (he.relax (by omega : 5476*δ+5400*δ ≤ 10876*δ)).mono ?_
  intro x hx
  have ht : C.Ready (g (C.T u.val.1 u.val.2 x.val)).val := hx.2.1
  rw [hg _ (hx.1.2 _ _)] at ht
  simp only [Jets.errorMap,LinearMap.sub_apply,comp_apply,Submodule.subtype_apply,
    hg _ (hx.1.2 _ _)]
  exact C.error_zero u hx.1.1 ht

include C in
theorem square_budget [IsAlgClosed K] (hδ : r = 6*m+δ) (hsize : r < (n+1)^8) :
    m ≤ 65*9^6*n*δ := by
  obtain ⟨g,hg⟩ := C.retract
  let F := C.jets.comp C.S.subtype
  let T (u : Dir 3 3) := g.comp ((C.T u.val.1 u.val.2).comp C.S.subtype)
  have he := Jets.growth_of_maps C.point (Prod.snd : Fin 3 × Fin r → Fin r)
    (n := n) (by rw [Fintype.card_fin,dir_card]; exact hsize) F T
    (fun _ _ h => Subtype.ext (C.jets_first h)) (by
      intro x hx
      have hh := C.jets_joint (fun i => (x i).val) hx
      funext i
      exact Subtype.ext (congrFun hh i))
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun u _ => C.sub_error_bound hδ g hg u
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ha
  have hh := he.trans (Nat.mul_le_mul_left _ ha)
  rw [dir_card] at hh
  have h := C.sdim hδ
  by_cases hn : n = 0
  · subst n
    norm_num at hsize
    omega
  · have hd : δ ≤ n*δ := Nat.le_mul_of_pos_left δ (by omega)
    nlinarith only [h,hh,hd,Nat.zero_le (n*δ)]

end Chart

theorem HasFormula.square_budget (h : HasFormula K 3 3 m r)
    (hδ : r = 6*m+δ) (hsize : r < (n+1)^8) : m ≤ 65*9^6*n*δ := by
  obtain ⟨S⟩ := (h.baseChange (algebraMap K (AlgebraicClosure K))).scheme
  obtain ⟨u,v,hu,hv,hn⟩ := Normalize.normalizer (p:=2) (k:=2) S
  let C := S.table (d:=2) (k:=2) (Function.Embedding.refl (Fin 3))
    ⟨Fin.succ,Fin.succ_injective _⟩ (fun _ => Fin.succ_ne_zero _) u v hu hv hn
  exact C.square_budget hδ hsize

end MMField
