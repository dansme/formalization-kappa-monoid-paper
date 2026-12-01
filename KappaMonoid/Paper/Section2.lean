/-
**Section 2 of the paper**: an index of its numbered results.

Each entry names the paper result, and the declaration that formalises it.  Unlike
`Paper/Section5.lean`, which restates §5 in the paper's own terms, this file is an index: the
`alias` checks only that the declaration exists — it copies the target's type, so it does not check
what that type is — and the docstring says which paper result it stands for.  Follow the name, or
`#check` the alias, to read the statement.

Results the development deliberately does not formalise are recorded at the foot of the file.
-/
import KappaMonoid.Modules.Corollary47
import KappaMonoid.Modules.Representatives
import KappaMonoid.Modules.Rings.Realisation
import KappaMonoid.Modules.Rings.Progenerator
import KappaMonoid.Modules.Rings.CyclicRealisable
import KappaMonoid.Core.Compatible
import KappaMonoid.Modules.Rings.Semisimple
import KappaMonoid.Examples
import KappaMonoid.Core.Cyclic
import KappaMonoid.Core.CyclicExtra
import KappaMonoid.Paper.Definition21
import KappaMonoid.Paper.Definition213

namespace KappaMonoid

namespace Paper

/-- **Definition 2.1** — `KappaMonoid.BareKMonoid`, in `Core/Bare.lean`: the definition
transcribed literally, the input of `KappaMonoid.KMonoid.ofBare`; `KappaMonoid.KMonoid.toBare` is
the other direction of its agreement with `KMonoid`. -/
alias definition_2_1_BareKMonoid := KappaMonoid.BareKMonoid

/-- **Definition 2.1** — `KappaMonoid.KMonoid.ofBare_toBare`, in `Paper/Definition21.lean`: the
round trip `KMonoid → Definition 2.1 → KMonoid` is the identity, as an equality of structures. -/
alias definition_2_1_ofBare_toBare := KappaMonoid.KMonoid.ofBare_toBare

/-- **Remark 2.2(1)** — summing over an arbitrary index set of cardinality `κ`: the sum
`∑[≤ κ] i, x i` takes a family indexed by any type of the right size, and
`KappaMonoid.KMonoid.sumOf_equiv` is the independence of the chosen bijection.  See `README.md`,
"Differences from the paper". -/
alias remark_2_2_1_sumOf_equiv := KappaMonoid.KMonoid.sumOf_equiv

/-- **Remark 2.2(1)**, the substance — `KappaMonoid.KMonoid.ofBare_sumOf`, in `Core/Bare.lean`:
for a `κ`-monoid given as in Definition 2.1, the sum over an arbitrary index type of size `≤ κ` is
the `κ`-indexed `Σ` of any zero-padded transport, and so is well defined; this rests on (A3),
`BareKMonoid.ksum_perm`. -/
alias remark_2_2_1_ofBare_sumOf := KappaMonoid.KMonoid.ofBare_sumOf

/-- **Examples 2.3(2)** — `KappaMonoid.ENNRealExample.instKMonoid`, in `Examples/ENNReal.lean`. -/

alias examples_2_3_2_instKMonoid := KappaMonoid.ENNRealExample.instKMonoid

/-- **Examples 2.3(3)** — `KappaMonoid.Fcard.instKMonoid`, in `Core/Cardinal.lean`. -/
alias examples_2_3_3_instKMonoid := KappaMonoid.Fcard.instKMonoid

/-- **Examples 2.3(1)** — `KappaMonoid.TrivExt.instKMonoid`, in `Examples/TrivExt.lean`. -/
alias examples_2_3_1_instKMonoid := KappaMonoid.TrivExt.instKMonoid

/-- **Examples 2.3(4)** — `KappaMonoid.ModuleClass.instKMonoid`, in `Modules/Class.lean`: a class
of modules closed under isomorphisms and `≤ κ`-indexed direct sums is a `κ`-monoid. -/
alias examples_2_3_4_instKMonoid := KappaMonoid.ModuleClass.instKMonoid

/-- **Examples 2.3(4)**, the choice of representatives — `KappaMonoid.ModuleClass.natMap_kIso`, in
`Modules/Representatives.lean`: for two sets of representatives `C`, `C'` of the same class of
modules (`ModuleClass.SameClass`), the natural bijection is a `κ`-monoid isomorphism. -/
alias examples_2_3_4_natMap_kIso := KappaMonoid.ModuleClass.natMap_kIso

/-- **Definition 2.4(1)** — `KappaMonoid.ModuleClass`, in `Modules/Class.lean`: `V^κ(C)` is
`C.carrier` with the `κ`-monoid structure of `ModuleClass.instKMonoid`. -/
alias definition_2_4_1_ModuleClass := KappaMonoid.ModuleClass


/-- **Definition 2.4(2)** — `KappaMonoid.projClass`, in `Modules/Projective.lean`.  The scoped
notation `V(R)` abbreviates `projClass R ℵ₀ le_rfl`, which is the paper's `V^{ℵ₀}(R)`. -/
alias definition_2_4_2_projClass := KappaMonoid.projClass

/-- **Definition 2.4(3)** — the paper's `V(R)`, the monoid of finitely generated projective
modules, is `(projClass R κ hκ).lambdaGenPart ℵ₀` — `KappaMonoid.ModuleClass.lambdaGenPart` at
`λ = ℵ₀`.  `KappaMonoid.addOf_unitClass_eq` identifies it with `add [R]`. -/
alias definition_2_4_3_lambdaGenPart := KappaMonoid.ModuleClass.lambdaGenPart


/-- **Lemma 2.5**, (A3) from (A1) and (A2) — `KappaMonoid.BareKMonoid.ksum_perm`, in
`Core/Bare.lean`: `Σ` is invariant under permutations of `κ`. -/
alias lemma_2_5_A3_ksum_perm := KappaMonoid.BareKMonoid.ksum_perm

/-- **Lemma 2.5**, (A4) — `KappaMonoid.KMonoid.ksum_comm`, in `Core/KMonoid.lean`: iterated sums
may be interchanged. -/
alias lemma_2_5_A4_ksum_comm := KappaMonoid.KMonoid.ksum_comm

/-- **After Lemma 2.5**: a `κ`-monoid is determined by its `κ`-indexed summation —
`KappaMonoid.KMonoid.ofBare`, in `Core/Bare.lean`, builds the whole structure from (A1) and (A2). -/
alias lemma_2_5_ofBare := KappaMonoid.KMonoid.ofBare

/-- **After Lemma 2.5**, second bullet: `(H, Σ²)` is a commutative monoid —
`KappaMonoid.SumData.addCommMonoid`, in `Core/SumData.lean`. -/
alias lemma_2_5_addCommMonoid := KappaMonoid.SumData.addCommMonoid

/-- **Definition 2.6** — `KappaMonoid.LMonoid.lcmul`, in `Core/LMonoid.lean`. -/
alias definition_2_6_lcmul := KappaMonoid.LMonoid.lcmul

/-- **Lemma 2.7(2) for a two-term sum of cardinals** — `KappaMonoid.KMonoid.cmul_add`, in `Core/KMonoid.lean`. -/
alias lemma_2_7_2_for_a_two_term_sum_of_cardinals_cmul_add := KappaMonoid.KMonoid.cmul_add

/-- **A companion of Lemma 2.7** — `KappaMonoid.KMonoid.cmul_cmul`, in `Core/KMonoid.lean`:
`α(βx) = (αβ)x`.  An auxiliary rule the paper does not state: Lemma 2.7 has three items and
this is not one of them. -/
alias lemma_2_7_companion_cmul_cmul := KappaMonoid.KMonoid.cmul_cmul

/-- **Lemma 2.7(1), first half** — `KappaMonoid.KMonoid.cmul_zero_cardinal`, in
`Core/KMonoid.lean`: `0x = 0`. -/
alias lemma_2_7_1_first_half_cmul_zero_cardinal := KappaMonoid.KMonoid.cmul_zero_cardinal

/-- **Lemma 2.7(1), second half** — `KappaMonoid.KMonoid.cmul_one`, in `Core/KMonoid.lean`. -/
alias lemma_2_7_1_second_half_cmul_one := KappaMonoid.KMonoid.cmul_one

/-- **Lemma 2.7(3)** — `KappaMonoid.KMonoid.cmul_sumOf`, in `Core/KMonoid.lean`. -/
alias lemma_2_7_3_cmul_sumOf := KappaMonoid.KMonoid.cmul_sumOf

/-- **Lemma 2.7(2)** — `KappaMonoid.KMonoid.cmul_sumOf_cardinal`, in `Core/KMonoid.lean`. -/
alias lemma_2_7_2_cmul_sumOf_cardinal := KappaMonoid.KMonoid.cmul_sumOf_cardinal

/-- **Lemma 2.7(2)** — `KappaMonoid.LMonoid.lcmul_add`, in `Core/LMonoid.lean`. -/
alias lemma_2_7_2_lcmul_add := KappaMonoid.LMonoid.lcmul_add

/-- **Lemma 2.7(3)** — `KappaMonoid.LMonoid.lcmul_lsumOf`, in `Core/LMonoid.lean`. -/
alias lemma_2_7_3_lcmul_lsumOf := KappaMonoid.LMonoid.lcmul_lsumOf

/-- **Lemma 2.7(2)** — `KappaMonoid.LMonoid.lcmul_lsumOf_cardinal`, in `Core/LMonoid.lean`. -/
alias lemma_2_7_2_lcmul_lsumOf_cardinal := KappaMonoid.LMonoid.lcmul_lsumOf_cardinal

/-- **Lemma 2.7(1)** — `KappaMonoid.LMonoid.lcmul_one`, in `Core/LMonoid.lean`. -/
alias lemma_2_7_1_lcmul_one := KappaMonoid.LMonoid.lcmul_one

/-- **Lemma 2.7(1)** — `KappaMonoid.LMonoid.lcmul_zero_cardinal`, in `Core/LMonoid.lean`. -/
alias lemma_2_7_1_lcmul_zero_cardinal := KappaMonoid.LMonoid.lcmul_zero_cardinal

/-- **Lemma 2.8(2)** — `KappaMonoid.KMonoid.add_cmul_top_eq`, in `Core/KMonoid.lean`. -/
alias lemma_2_8_2_add_cmul_top_eq := KappaMonoid.KMonoid.add_cmul_top_eq

/-- **Lemma 2.8**, the idempotence step `x + κx = κx` used in the proofs of both parts —
`KappaMonoid.KMonoid.add_cmul_top_self`, in `Core/KMonoid.lean`. -/
alias lemma_2_8_2_the_key_idempotence_step_of_the_swindle_add_cmul_top_self := KappaMonoid.KMonoid.add_cmul_top_self

/-- **Lemma 2.8(1)** — `KappaMonoid.KMonoid.isConical`, in `Core/KMonoid.lean`. -/
alias lemma_2_8_1_isConical := KappaMonoid.KMonoid.isConical

/-- **Lemma 2.8(2)** — `KappaMonoid.LMonoid.add_lcmul_eq`, in `Core/LMonoid.lean`. -/
alias lemma_2_8_2_add_lcmul_eq := KappaMonoid.LMonoid.add_lcmul_eq

/-- **Proposition 2.9(2)** — `KappaMonoid.exists_unique_lift`, in `Core/Free.lean`. -/
alias proposition_2_9_2_exists_unique_lift := KappaMonoid.exists_unique_lift

/-- **Proposition 2.9(2)** — `KappaMonoid.hom_ext`, in `Core/Free.lean`. -/
alias proposition_2_9_2_hom_ext := KappaMonoid.hom_ext

/-- **Proposition 2.9(2)** — `KappaMonoid.isLMonoidHom_lift`, in `Core/Free.lean`. -/
alias proposition_2_9_2_isLMonoidHom_lift := KappaMonoid.isLMonoidHom_lift

/-- **Proposition 2.9(1)** — `KappaMonoid.isLSubmonoid_FreeL`, in `Core/Free.lean`. -/
alias proposition_2_9_1_isLSubmonoid_FreeL := KappaMonoid.isLSubmonoid_FreeL

/-- **Proposition 2.9(2)** — `KappaMonoid.lift_iota`, in `Core/Free.lean`. -/
alias proposition_2_9_2_lift_iota := KappaMonoid.lift_iota

/-- **Definition 2.10(1)** — `KappaMonoid.KMonoid.IsAlphaGenerated`, in `Core/KMonoid.lean`. -/
alias definition_2_10_1_IsAlphaGenerated := KappaMonoid.KMonoid.IsAlphaGenerated

/-- **Definition 2.10(2)** — `KappaMonoid.KMonoid.IsCyclicKMonoid`, in `Core/KMonoid.lean`. -/
alias definition_2_10_2_IsCyclicKMonoid := KappaMonoid.KMonoid.IsCyclicKMonoid

/-- **Definition 2.10(1)** — `KappaMonoid.isAlphaGenerated_iff`, in `Core/Free.lean`. -/
alias definition_2_10_1_isAlphaGenerated_iff := KappaMonoid.isAlphaGenerated_iff

/-- **Definition 2.11** — `KappaMonoid.KMonoid.IsOrderUnit`, in `Core/OrderUnit.lean`: for every
`x` there is `y` with `x + y = κ u`, written `x ≼ κ u` with the algebraic preorder
`KappaMonoid.AddLe`. -/
alias definition_2_11_IsOrderUnit := KappaMonoid.KMonoid.IsOrderUnit

/-- **Lemma 2.12** — `KappaMonoid.KMonoid.eq_cmul_top_of_add`, in `Core/OrderUnit.lean`. -/
alias lemma_2_12_eq_cmul_top_of_add := KappaMonoid.KMonoid.eq_cmul_top_of_add

/-- **Definition 2.13** — `KappaMonoid.LMonoid`, declared in `Core/SumData.lean` (its API is in
`Core/LMonoid.lean`): the class of `λ⁻`-monoids. -/
alias definition_2_13_LMonoid := KappaMonoid.LMonoid

/-- **Definition 2.13**, verbatim — `KappaMonoid.PaperLMonoid`, in `Paper/Definition213.lean`: `Σ`
partial on `H^(λ)`, (B1) at a distinguished index, (B2) for families with fewer than `λ` nonzero
rows and columns. -/
alias definition_2_13_PaperLMonoid := KappaMonoid.PaperLMonoid

/-- **Definition 2.13** ⇒ `LMonoid` — `KappaMonoid.LMonoid.ofPaper`; its sums are zero-padded
`Σ`'s along any embedding (`PaperLMonoid.ofPaper_lsumOf`). -/
alias definition_2_13_ofPaper := KappaMonoid.LMonoid.ofPaper

/-- **Definition 2.13** ⇐ `LMonoid` — `KappaMonoid.LMonoid.toPaper`. -/
alias definition_2_13_toPaper := KappaMonoid.LMonoid.toPaper

/-- **Definition 2.13**: the round trip `LMonoid → Definition 2.13 → LMonoid` is the identity —
`KappaMonoid.LMonoid.ofPaper_toPaper`. -/
alias definition_2_13_ofPaper_toPaper := KappaMonoid.LMonoid.ofPaper_toPaper

/-- **Definition 2.13**: the round trip `Definition 2.13 → LMonoid → Definition 2.13` recovers `Σ` —
`KappaMonoid.PaperLMonoid.toPaper_ofPaper_sigma`. -/
alias definition_2_13_toPaper_ofPaper_sigma := KappaMonoid.PaperLMonoid.toPaper_ofPaper_sigma

/-- **Remark 2.14** — `KappaMonoid.LMonoid.ofLE`, in `Core/LMonoid.lean`: restriction of a
`λ'⁻`-monoid to a `λ⁻`-monoid for regular `λ ≤ λ'`.  Both halves of the remark's first paragraph are
instances: a `κ`-monoid is a `(κ⁺)⁻`-monoid by definition (`KMonoid` extends
`LMonoid (Order.succ κ)`), and a `κ⁻`-monoid is a `λ`-monoid for every `λ < κ` (`ofLE` at `λ⁺ ≤ κ`). -/
alias remark_2_14_ofLE := KappaMonoid.LMonoid.ofLE

/-- **Remark 2.14**, the converse — `KappaMonoid.LMonoid.ofCompatible`, in `Core/Compatible.lean`:
a compatible family of `λ`-monoid structures for all infinite `λ < κ` (`κ` regular) defines a
`κ⁻`-monoid structure.  It needs `κ > ℵ₀`, which the paper does not say: for `κ = ℵ₀` there is
no infinite `λ < κ`, so the family is empty and determines nothing. -/
alias remark_2_14_ofCompatible := KappaMonoid.LMonoid.ofCompatible

/-- **Remark 2.14** — `KappaMonoid.LMonoid.kMonoidOfLT_ofCompatible`, in `Core/Compatible.lean`:
restricting `ofCompatible` to `λ < κ` gives back the `λ`-monoid it was built from. -/
alias remark_2_14_kMonoidOfLT_ofCompatible := KappaMonoid.LMonoid.kMonoidOfLT_ofCompatible

/-- **Remark 2.14** — `KappaMonoid.LMonoid.ofCompatible_kMonoidOfLT`, in `Core/Compatible.lean`:
a `κ⁻`-monoid is rebuilt by `ofCompatible` from its restrictions. -/
alias remark_2_14_ofCompatible_kMonoidOfLT := KappaMonoid.LMonoid.ofCompatible_kMonoidOfLT


/-! ## Unnumbered claims of §2 -/

/-- **After Lemma 2.5**, second bullet: `(H, Σ²)` is commutative —
`KappaMonoid.BareKMonoid.ksum_pair_comm`, in `Paper/Definition21.lean`: a two-term `Σ` does not
depend on the order of its terms, for any structure satisfying only (A1) and (A2). -/
alias lemma_2_5_ksum_pair_comm := KappaMonoid.BareKMonoid.ksum_pair_comm

/-- **After Proposition 2.9**: `F_κ(B) = F_κ^B` when `#B ≤ κ` — `KappaMonoid.FreeK_eq_univ`, in
`Core/Free.lean`. -/
alias after_prop_2_9_FreeK_eq_univ := KappaMonoid.FreeK_eq_univ

/-- **After Proposition 2.9**, for `λ⁻` — `KappaMonoid.mem_FreeL_of_mk_lt`: every family indexed by
a basis of size `< λ` lies in `F_{λ⁻}(B)`. -/
alias after_prop_2_9_mem_FreeL_of_mk_lt := KappaMonoid.mem_FreeL_of_mk_lt

/-- **§2.2, before Definition 2.11** —
`KappaMonoid.Projective.exists_add_eq_nsmul_of_isProgenerator`, in
`Modules/Rings/Progenerator.lean`: in `V(R)` the class of every progenerator is an order-unit. -/
alias section_2_2_orderUnit_of_isProgenerator :=
  KappaMonoid.Projective.exists_add_eq_nsmul_of_isProgenerator

/-- **§2.2, before Definition 2.11**: in `V^κ(R)` the class `[R]` is an order-unit —
`KappaMonoid.Projective.isOrderUnit_unitClass`, in `Modules/Rings/ProjOrderUnit.lean`.  For
progenerators, `KappaMonoid.KMonoid.IsOrderUnit.of_le_nsmul` transfers it. -/
alias section_2_2_isOrderUnit_unitClass := KappaMonoid.Projective.isOrderUnit_unitClass

/-- **Before Corollary 4.7** (tex 1612): `add_λ(x) = add(⟨x⟩_λ)` —
`KappaMonoid.KMonoid.addOfCard_eq_add_closure`, in `Core/CyclicExtra.lean`. -/
alias add_lambda_eq_add_closure := KappaMonoid.KMonoid.addOfCard_eq_add_closure


/-! ## Formalised beyond the current version of the paper

An earlier version of the paper had a preorder `≼` (a definition), faithful order-units and the
size filtration `H_α` (in its definition of order-units, with an example for `V^κ(R)`), and a
subsection of basic realisation results: cyclic `κ`-monoids generated by a faithful order-unit,
their realisation by free modules via Leavitt's theorem, and semisimple rings.  The current version
omits all of it.  The formalisation keeps it — faithful order-units are used in the §5 preamble
(`TwoGen/Extra.lean`) — under descriptive names, indexed here. -/

/-- The algebraic preorder `a ≼ b`, `∃ c, a + c = b` — `KappaMonoid.AddLe`, in
`Core/OrderUnit.lean`. -/
alias extra_AddLe := KappaMonoid.AddLe

/-- Faithful order-units — `KappaMonoid.KMonoid.IsFaithful`, in `Core/OrderUnit.lean`: `β u ⋠ α u`
for all cardinals `α < β ≤ κ` with `β` infinite. -/
alias extra_IsFaithful := KappaMonoid.KMonoid.IsFaithful

/-- `[R]` is a faithful order-unit of `V^κ(R)` for nonzero `R` —
`KappaMonoid.Projective.isFaithful_unitClass`, in `Modules/Rings/ProjOrderUnit.lean`. -/
alias extra_isFaithful_unitClass := KappaMonoid.Projective.isFaithful_unitClass

/-- The class of every progenerator is a faithful order-unit of `V^κ(R)` —
`KappaMonoid.Projective.isFaithful_of_isProgenerator`, in `Modules/Rings/Progenerator.lean`. -/
alias extra_isFaithful_of_isProgenerator :=
  KappaMonoid.Projective.isFaithful_of_isProgenerator

/-- Monoid half: `v` is a faithful order-unit if `u` is and `u ≼ n v`, `v ≼ m u` —
`KappaMonoid.KMonoid.IsFaithful.of_le_nsmul`, in `Core/OrderUnitTransfer.lean`. -/
alias extra_isFaithful_of_le_nsmul := KappaMonoid.KMonoid.IsFaithful.of_le_nsmul

/-- The size filtration of `V^κ(R)` with respect to `[R]`: `H_α = V^α(R)` for every infinite
`α ≤ κ` — `KappaMonoid.Projective.part_unitClass_eq_of_aleph0_le`, in
`Modules/Rings/Progenerator.lean`. -/
alias extra_part_unitClass_eq_of_aleph0_le :=
  KappaMonoid.Projective.part_unitClass_eq_of_aleph0_le

/-- The size filtration: `H_0 = V(R)` — `KappaMonoid.Projective.part_unitClass_zero`. -/
alias extra_part_unitClass_zero := KappaMonoid.Projective.part_unitClass_zero

/-- The size filtration: `H_{ℵ₀} = V^{ℵ₀}(R)` — `KappaMonoid.Projective.part_unitClass_aleph0`. -/
alias extra_part_unitClass_aleph0 := KappaMonoid.Projective.part_unitClass_aleph0

/-- The generator of a cyclic `κ`-monoid is an order-unit —
`KappaMonoid.KMonoid.isOrderUnit_of_kGenerates`, in `Core/CyclicExtra.lean`. -/
alias extra_isOrderUnit_of_kGenerates := KappaMonoid.KMonoid.isOrderUnit_of_kGenerates

/-- A cyclic `κ`-monoid generated by a faithful order-unit is `C₀ ⊎ {α : ℵ₀ ≤ α ≤ κ}`: the
disjointness and the parametrisation — `KappaMonoid.KMonoid.cyclic_decomp_of_isFaithful`, in
`Core/Cyclic.lean`. -/
alias extra_cyclic_decomp_of_isFaithful := KappaMonoid.KMonoid.cyclic_decomp_of_isFaithful

/-- The same, the bijection — `KappaMonoid.KMonoid.equivFinitePartSumCard`. -/
alias extra_equivFinitePartSumCard := KappaMonoid.KMonoid.equivFinitePartSumCard

/-- The same, *"with the obvious operation"* — `KappaMonoid.KMonoid.finitePart_add_rules`, the
three rules for binary `+` on `C₀ ⊎ {α : ℵ₀ ≤ α ≤ κ}`. -/
alias extra_finitePart_add_rules := KappaMonoid.KMonoid.finitePart_add_rules

/-- The obvious `κ`-sum on `C₀ ⊎ {α : ℵ₀ ≤ α ≤ κ}` — `KappaMonoid.KMonoid.splitSum`, in
`Core/CyclicExtra.lean`: a finite sum in `C₀` when the sizes add up to a finite cardinal, and the
cardinal sum of the sizes otherwise; `splitKMonoid` makes it a `κ`-monoid. -/
alias extra_splitSum := KappaMonoid.KMonoid.splitSum

/-- The isomorphism of `κ`-monoids `C ≅ C₀ ⊎ {α : ℵ₀ ≤ α ≤ κ}` —
`KappaMonoid.KMonoid.cyclic_kIso_split`. -/
alias extra_cyclic_kIso_split := KappaMonoid.KMonoid.cyclic_kIso_split

/-- Every cyclic monoid is `ℕ₀` or `C_{m,n}` — `cyclicMonoidClassification`, in
`ForMathlib/CyclicMonoid.lean`. -/
alias extra_cyclicMonoidClassification := cyclicMonoidClassification

/-- Leavitt's theorem, a ring with `V(𝓕) ≅ C_{m,n}` for `m, n ≥ 1` — `KappaMonoid.leavittData`,
in `Modules/Rings/Leavitt.lean`, derived from the Bergman–Dicks realisation theorem. -/
alias extra_leavittData := KappaMonoid.leavittData

/-- Realising `C_{0,n}` forces `R = 0` and `n = 1` —
`KappaMonoid.subsingleton_of_realises_cyclicRel_zero`, in `Modules/Rings/CyclicRealisable.lean`. -/
alias extra_subsingleton_of_realises_cyclicRel_zero :=
  KappaMonoid.subsingleton_of_realises_cyclicRel_zero

/-- The realisable cyclic monoids `V(𝓕)` are exactly `ℕ₀`, `C_{m,n}` with `m, n ≥ 1`, and
`C_{0,1}` — `KappaMonoid.cyclicRel_realisable_iff`. -/
alias extra_cyclicRel_realisable_iff := KappaMonoid.cyclicRel_realisable_iff

/-- The rank relation of every ring is one of these — `KappaMonoid.rankRel_classification`. -/
alias extra_rankRel_classification := KappaMonoid.rankRel_classification

/-- The class `𝓕^κ` of free modules, an instance of Definition 2.4(1) —
`KappaMonoid.FreeMod.freeClass`, in `Modules/Rings/FreeModules.lean`. -/
alias extra_freeClass := KappaMonoid.FreeMod.freeClass

/-- A cyclic `κ`-monoid generated by a faithful order-unit is `V^κ(𝓕^κ)` for some ring —
`KappaMonoid.freeClass_realises_of_isFaithful`, in `Modules/Rings/Realisation.lean`. -/
alias extra_freeClass_realises_of_isFaithful := KappaMonoid.freeClass_realises_of_isFaithful

/-- Over a nonzero ring, `V^κ(𝓕^κ)` is cyclic, generated by the faithful order-unit `[R]` —
`KappaMonoid.freeClass_isCyclic_faithful`, in `Modules/Rings/CyclicRealisable.lean`. -/
alias extra_freeClass_isCyclic_faithful := KappaMonoid.freeClass_isCyclic_faithful

/-- The `κ`-monoids `V^κ(𝓕^κ)` over nonzero rings are precisely the cyclic ones generated by a
faithful order-unit — `KappaMonoid.freeClass_realisable_iff`. -/
alias extra_freeClass_realisable_iff := KappaMonoid.freeClass_realisable_iff

/-- A semisimple ring with `n` isomorphism classes of simple modules has `V^κ(R) ≅ F_κ^n` —
`KappaMonoid.semisimple_projClass_kIso`, in `Modules/Rings/Semisimple.lean`. -/
alias extra_semisimple_projClass_kIso := KappaMonoid.semisimple_projClass_kIso

/-- For every `n` there is a semisimple ring `R` with `V^κ(R) ≅ F_κ^n` —
`KappaMonoid.exists_semisimple_projClass_kIso`, with the witness `KappaMonoid.simpleListPi`, the
`n` simple classes of `Fin n → k`. -/
alias extra_exists_semisimple_projClass_kIso := KappaMonoid.exists_semisimple_projClass_kIso


/-! ## Not formalised

Every numbered item of §2 is above, including both halves of Remark 2.14.  Definition 2.1,
Definition 2.13 (`λ⁻`-monoids) and the first half of Remark 2.14 are the classes
`KMonoid`/`LMonoid` and `LMonoid.ofLE` themselves, so they appear as definitions rather than as
results; `Paper/Definition21.lean` and `Paper/Definition213.lean` transcribe Definitions 2.1 and
2.13 literally and prove they agree with `KMonoid` and `LMonoid`.  Remark 2.2(2) is a pointer to
the literature. -/

end Paper

end KappaMonoid
