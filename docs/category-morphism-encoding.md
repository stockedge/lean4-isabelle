# Guarded category morphisms

The bridge supports two exact category interfaces. The direct `CategoryTheory.Category` fixture shape has `Hom`, `id`, `comp`, `id_comp`, `comp_id` and `assoc`. The inherited shape extends `Quiver` with `CategoryStruct.id` and `CategoryStruct.comp`, then supplies `Category.id_comp` and `Category.comp_id`; it may optionally include `Category.assoc`. All supported shapes are checked against constructor fields, projection metadata and law types before translation.

For each supported category dictionary, HOL uses an object type, a payload type, a set `bridge_category_homN X Y` for each hom fiber, and indexed identity and composition functions. A morphism is represented as `(source, (target, payload))`. Each translated morphism carries endpoint equalities and an explicit payload-membership guard, so the representation permits empty hom fibers, including between distinct objects. Identity and composition operations are constrained only on valid hom fibers.

The bridge emits identity closure, composition closure and both identity laws for each category. It adds an associativity assumption only when the class has a validated associativity field and the proposition uses that law or contains nested composition. Nested composition in the three-field inherited shape does not introduce an associativity premise. The regression tests cover two distinct category dictionaries in pair, interleaved and swapped binder order.

`category-test.mjs` checks direct and `autoParam` identity laws, the two-dictionary cases, inherited identity and associativity, absence of an unprovided associativity premise, and malformed direct and inherited class shapes. It replays the direct, `autoParam` and inherited theories with Isabelle. Run it with Lean 4.37.1 and Isabelle2025-2 installed; `.github/workflows/category-morphism.yml` runs the same check.

This is a guarded encoding of the listed class shapes, not a general translation of category theory. It does not support `Functor`, `NatTrans`, `Iso`, additional inherited laws, or arbitrary category classes with different field layouts.
