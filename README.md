# Monoidal

> Formalized monoidal category theory in Lean 4: tensor coherence, closed monoidal structures, $V$-enrichment, and bicategories of relations.

## Module Architecture

- **`Monoidal`** — Core tensor structures, associators, unitors, and coherence conditions.
- **`Monoidal.Closed`** — Internal homs, currying, and adjunctions (providing the natural categorical interface for quantales).
- **`Monoidal.Enrichment`** — $V$-enriched categories, enriched functors, and change of base.
- **`Monoidal.Relations`** — Carboni–Walters bicategories of relations, Frobenius/comonoid structures, and relational calculus embeddings.
