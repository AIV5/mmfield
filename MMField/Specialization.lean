module

public import MMField.Slope
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-! Specialization of a formula to a finite extension and invariance of
the exact rank under extensions of an algebraically closed base field. -/
noncomputable section
namespace MMField

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L] {p q m r : ℕ}

private def entries {a b : ℕ} (X : Fin r → Mat L a b) : Set L :=
  Set.range fun z : Fin r × Fin a × Fin b => X z.1 z.2.1 z.2.2

omit [Field L] in
private theorem finite_entries {a b : ℕ} (X : Fin r → Mat L a b) :
    (entries X).Finite := Set.finite_range _

omit [Field L] in
private theorem entry_mem {a b : ℕ} (X : Fin r → Mat L a b) (t i j) :
    X t i j ∈ entries X := ⟨(t,i,j),rfl⟩

/-- All coefficients can be specialized at once. Only the length is
preserved, and individual summands may become zero in the residue field. -/
theorem HasFormula.specialize (K : Type u) [Field K] [Algebra K L] (h : HasFormula L p q m r) :
    ∃ (E : Type v) (_ : Field E) (_ : Algebra K E),
      Module.Finite K E ∧ HasFormula E p q m r := by
  obtain ⟨U,V,W,h⟩ := h.coefficients
  let s := (entries U ∪ entries V) ∪ entries W
  let A := Algebra.adjoin K s
  have hs : s.Finite := ((finite_entries U).union (finite_entries V)).union (finite_entries W)
  have ht : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have he : Module.Finite K (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  refine ⟨A ⧸ I, inferInstance, inferInstance, he, Coefficients.formula ?_⟩
  let a := fun t i j => (⟨U t i j,Algebra.subset_adjoin
    (show U t i j ∈ s from Or.inl (Or.inl (entry_mem U t i j)))⟩ : A)
  let b := fun t i j => (⟨V t i j,Algebra.subset_adjoin
    (show V t i j ∈ s from Or.inl (Or.inr (entry_mem V t i j)))⟩ : A)
  let c := fun t i j => (⟨W t i j,Algebra.subset_adjoin
    (show W t i j ∈ s from Or.inr (entry_mem W t i j))⟩ : A)
  refine ⟨fun t => Matrix.of fun i j => f (a t i j),
          fun t => Matrix.of fun i j => f (b t i j),
          fun t => Matrix.of fun i j => f (c t i j), ?_⟩
  intro i j k l x y
  have H : ∑ t, a t i j * b t k l * c t x y = if i=x ∧ j=k ∧ l=y then 1 else 0 := by
    have hinj : Function.Injective A.val := fun _ _ heq => Subtype.ext heq
    apply hinj
    simpa [map_sum,map_mul,apply_ite A.val,a,b,c] using h i j k l x y
  simpa [map_sum,map_mul,apply_ite f] using congrArg f H

theorem HasFormula.descend_closed [IsAlgClosed K] (f : K →+* L)
    (h : HasFormula L p q m r) : HasFormula K p q m r := by
  let _ := f.toAlgebra
  obtain ⟨E,_,_,_,he⟩ := h.specialize K
  let g : E →ₐ[K] K := IsAlgClosed.lift
  exact he.baseChange g.toRingHom

theorem rank_closed [IsAlgClosed K] (f : K →+* L) (p q m : ℕ) :
    rank L p q m = rank K p q m :=
  le_antisymm (rank_baseChange f p q m) ((optimal L p q m).descend_closed f).rank_le

theorem slope_closed [IsAlgClosed K] (f : K →+* L) (p q : ℕ) :
    slope L p q = slope K p q := by
  have h := funext (rank_closed f p q)
  rw [slope_eq_sInf, slope_eq_sInf, h]

end MMField
