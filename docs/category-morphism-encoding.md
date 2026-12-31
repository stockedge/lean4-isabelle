# Guarded category morphisms

The bridge supports the direct `CategoryTheory.Category` interface used by the small category fixtures: `Hom`, `id`, `comp`, `id_comp`, `comp_id` and `assoc`. It checks exact projection names and requires the object type marker and instance marker to belong to the same category binder.

For each supported dictionary, HOL uses an object type, a payload type, a set `bridge_category_homN X Y` for every hom fiber, and indexed identity and composition functions. A morphism is represented as `(source, (target, payload))`. The HOL type alone does not assert that the payload belongs to any fiber: each source-typed morphism gets endpoint equalities and an explicit payload-membership guard. This permits empty hom fibers, including between distinct objects.

The emitted category assumption states identity closure, composition closure, both identity laws, and associativity. Composition equations are guarded by membership of every input in the corresponding hom fiber. The model places no equations on compositions of invalid morphisms.

`CategoryRegression.lean` checks a direct `id_comp` theorem and a theorem using two category dictionaries. The first must translate and pass Isabelle; the second must remain rejected. Run `node category-test.mjs` with Lean 4.37.1 and Isabelle2025-2 installed. The same check runs in `.github/workflows/category-morphism.yml`.

The encoding does not yet support multiple category dictionaries in one proposition, inherited `CategoryStruct`/`Quiver` fields, or higher structures such as `Functor`, `NatTrans` and `Iso`. Those cases stay rejected; this focused check is not a claim of coverage for the full category fixtures.
