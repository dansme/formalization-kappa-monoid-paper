/-
**Examples 2.3(4)**, the choice of representatives, of

  Zahra Nazemian and Daniel Smertnig,
  *A monoid-theoretical approach to infinite direct-sum decompositions of modules*:

if `S'` is another set of representatives of the isomorphism classes of `C`, the natural bijection
between `S` and `S'` is a `κ`-monoid isomorphism.  So `V^κ(C)` does not depend on the choice.

A `ModuleClass` is such a set of representatives: `carrier` indexes them, `rep` picks them, and
`eq_of_iso` says that distinct ones are non-isomorphic.  Two of them present the same class of
modules when every representative of each is isomorphic to one of the other (`SameClass`); the
natural bijection sends a representative to the isomorphic one (`natMap`).
-/
import KappaMonoid.Modules.Class

universe u

open Cardinal

namespace KappaMonoid

namespace ModuleClass

variable {R : Type u} [Ring R] {κ : Cardinal.{u}} {C C' : ModuleClass R κ}

/-- `C` and `C'` are two sets of representatives of the same class of modules: every
representative of each is isomorphic to a representative of the other. -/
def SameClass (C C' : ModuleClass R κ) : Prop :=
  (∀ a : C.carrier, ∃ b : C'.carrier, Nonempty (C.rep a ≃ₗ[R] C'.rep b)) ∧
    ∀ b : C'.carrier, ∃ a : C.carrier, Nonempty (C'.rep b ≃ₗ[R] C.rep a)

/-- The natural map from one set of representatives to the other: `[M]` goes to the
representative isomorphic to `M`. -/
noncomputable def natMap (h : SameClass C C') (a : C.carrier) : C'.carrier :=
  (h.1 a).choose

theorem natMap_spec (h : SameClass C C') (a : C.carrier) :
    Nonempty (C.rep a ≃ₗ[R] C'.rep (natMap h a)) :=
  (h.1 a).choose_spec

/-- `natMap h a` is *the* representative isomorphic to `C.rep a`. -/
theorem natMap_eq_of_iso (h : SameClass C C') {a : C.carrier} {b : C'.carrier}
    (e : Nonempty (C.rep a ≃ₗ[R] C'.rep b)) : natMap h a = b :=
  C'.eq_of_iso ((natMap_spec h a).some.symm.trans e.some)

theorem natMap_bijective (h : SameClass C C') : Function.Bijective (natMap h) := by
  refine ⟨fun a a' haa' => C.eq_of_iso ?_, fun b => ?_⟩
  · have e' := (natMap_spec h a').some
    rw [← haa'] at e'
    exact (natMap_spec h a).some.trans e'.symm
  · obtain ⟨a, ⟨e⟩⟩ := h.2 b
    exact ⟨a, natMap_eq_of_iso h ⟨e.symm⟩⟩

theorem isKHom_natMap (h : SameClass C C') : KMonoid.IsKHom κ (natMap h) := by
  refine ⟨?_, fun x => ?_⟩
  · -- both zeros are represented by zero modules
    rw [instKMonoid_zero, instKMonoid_zero]
    have := C.subsingleton_rep_zero
    have := C'.subsingleton_rep_zero
    exact natMap_eq_of_iso h ⟨LinearEquiv.ofSubsingleton _ _⟩
  · rw [instKMonoid_ksum, instKMonoid_ksum]
    exact natMap_eq_of_iso h ⟨(C.dsum_iso x).some
      ≪≫ₗ DirectSum.congrLinearEquiv (fun i => (natMap_spec h (x i)).some)
      ≪≫ₗ (C'.dsum_iso (natMap h ∘ x)).some.symm⟩

/-- **Examples 2.3(4)**: if `C` and `C'` are two sets of representatives of the same class of
modules, the natural bijection between them is an isomorphism of `κ`-monoids. -/
theorem natMap_kIso (h : SameClass C C') :
    KMonoid.IsKHom κ (natMap h) ∧ Function.Bijective (natMap h) :=
  ⟨isKHom_natMap h, natMap_bijective h⟩

end ModuleClass

end KappaMonoid
