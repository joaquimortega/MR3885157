#!/usr/bin/env python3
"""Write formalization.yaml from the header below and the list of theorems in comparator/config.json."""
import glob, json, re
T = json.load(open("comparator/config.json"))["theorem_names"]
files = sorted(glob.glob("ContractiveBergman/**/*.lean", recursive=True))
src = {f: open(f, encoding="utf-8").read() for f in files}
lines = sum(s.count("\n") for s in src.values())


def where(t):
    n = re.escape(t.removeprefix("ContractiveBergman."))
    r = [f for f, s in src.items() if re.search(rf"^theorem {n}(?![\w.'])", s, re.M)]
    r.sort(key=lambda f: f.count("/"))  # helpers with the same name are in subfolders
    assert r and (len(r) == 1 or r[0].count("/") < r[1].count("/")), (t, r)
    return r[0]


HEAD = f'''# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
# formalization.yaml (v0.4): repo-root metadata for this formalization project. Written by scripts/make_yaml.py.

version: "v0.4"

project:
  name: "Contractive inequalities for Bergman spaces and multiplicative Hankel forms (Bayart–Brevig–Haimi–Ortega-Cerdà–Perfekt 2019)"
  description: >-
    A Lean 4 / Mathlib formalization of F. Bayart, O. F. Brevig, A. Haimi, J. Ortega-Cerdà, K.-M. Perfekt,
    "Contractive inequalities for Bergman spaces and multiplicative Hankel forms", Trans. Amer. Math. Soc.
    371 (2019), 681–707 (MR3885157).

    Setting. The weighted Bergman spaces of the unit disc, of the polydisc in any number of variables and
    of Dirichlet series, and the multiplicative Hankel forms on them.

    Main results formalized: contractive inclusions between Bergman spaces with their cases of equality
    (Theorem 1, for every α > 1, and the general inclusion that the paper asks as a question), the
    variational problem (Lemma 5), hypercontractivity of the Poisson kernel (Theorem 6), the inequalities
    for Dirichlet series (Theorems 10–12), the multiplicative Hilbert matrix (Theorem 13), the failure of the
    weak factorization of A¹ of the infinite polydisc (Theorem 15), Hankel forms and Hilbert–Schmidt forms
    (Theorems 16, 17, 20), and Carleson measures on the infinite polydisc (Theorems 22, 24).

    Techniques. Superlevel sets and the isoperimetric inequality of the hyperbolic plane; entropy of Poisson
    extensions on the sphere; one-dimensional transport; Minkowski's inequality for infinite products;
    Schur's test on dyadic blocks and Rankin's trick for sums of divisor functions.

    The formalization was directed by an author of the paper (J. Ortega-Cerdà). NOTEBOOK.md records the
    errors and gaps, the misprints, and the simplifications; a corrected version of the paper is
    fixed/contractive_bergman_fixed.pdf.
  authors:
    - "Claude Opus 5.6 and Claude Sonnet 5.6 (Anthropic), multi-agent run in Claude Code"
    - "Joaquim Ortega-Cerdà (direction)"
  responsible_maintainers:
    - "Joaquim Ortega-Cerdà"
  license: "Apache-2.0"

repository:
  role: "substantive-development"

sources:
  - title: "Contractive inequalities for Bergman spaces and multiplicative Hankel forms"
    authors: ["Frédéric Bayart", "Ole Fredrik Brevig", "Antti Haimi", "Joaquim Ortega-Cerdà", "Karl-Mikael Perfekt"]
    id: "Trans. Amer. Math. Soc. 371 (2019), 681–707; doi:10.1090/tran/7290; arXiv:1701.06897; MR3885157"
    type: "article"
    location: "the whole paper"
    relationship: "formalizes"
    note: >-
      The gaps and errors found, and how they are repaired, are in NOTEBOOK.md.
    author_endorsement: "participated"

related_formalizations:
  - id: "https://github.com/joaquimortega/MR4929479"
    relationship: "builds-on"
    note: >-
      The folder Monotonicity/ is a copy of the part of this project (commit de20dd92) about the hyperbolic
      plane: a comparison theorem of Kulikov, Nicola, Ortega-Cerdà and Tilli.
  - id: "https://github.com/joaquimortega/MR2993031"
    relationship: "builds-on"
    note: "Some lemmas on weak products (Lemma 14) are adapted from this project."
  - id: "https://github.com/joaquimortega/AnalysisToolkit"
    relationship: "builds-on"
    note: "Dependency (v0.3.0); it fixes the versions of Mathlib and Tau Ceti."
  - id: "https://github.com/TauCetiProject/TauCeti"
    relationship: "builds-on"
    note: >-
      Dependency (commit b1f62893): Poisson integrals in balls, divergence theorem, Riemannian metric of the
      upper half-plane, Sard's theorem, Minkowski's integral inequality.

classification:
  arxiv: ["math.FA", "math.CV", "math.NT"]
  msc2020: ["30H20", "47B35", "30B50"]

status:
  scope: >-
    {len(T)} theorems checked by comparator, without sorry and without hypotheses from the literature.
    {len(files)} files, {lines} lines, and the copied folder Monotonicity/.
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: ["propext", "Classical.choice", "Quot.sound"]
  main_results:
'''
TAIL = '''
automation:
  methods:
    - method: "agent"
      models: ["claude-opus-5-6"]
      framework: "Claude Code"
      tool_setup: >-
        One coordinator session: definitions, statements, a proof document per module, merging, the
        corrected paper. Four independent referee agents reviewed the statements and the proof documents.
        Each implementer worked in its own git worktree with a memory-capped build wrapper; a script listed
        at every merge the statements that had changed.
      cost:
        wall_time: "@WALL@"
        spend_usd: "subscription-based usage"
        hardware: "API-only; Lean builds on one Linux workstation"
      prompting_notes: >-
        Guides for implementers and reviewers (blueprint/GUIDE_*.md); statements frozen after review.
    - method: "agent"
      models: ["claude-sonnet-5-6"]
      framework: "Claude Code"
      tool_setup: "Implementers: proofs of the reviewed scaffold from the module documents, and the quality pass."
      cost:
        wall_time: "included above"
        spend_usd: "subscription-based usage"
        hardware: "API-only"
  spend_usd: "subscription-based usage"

fidelity:
  divergences: >-
    Norms take values in [0,∞], so "bounded" means "finite". The norm of A^p_α is the supremum over the
    dilations, which covers the Hardy space, α = 1. The spaces of the polydisc are closures of the
    polynomials in L^p of a product measure, for any set of variables; Dirichlet series are given by their
    coefficients and the Bohr lift. Hankel forms are given on polynomials by the coefficients of the symbol.
    The weak product norm uses countable sums. In Lemma 5 the Sobolev space is the closure of the smooth
    functions with compact support. Corrected statements: in the second part of Lemma 9 all the r_j are
    smaller than 1, and the Remark after Theorem 6 has the condition r² ≤ α/(α+1). Theorem 1 is proved for
    every α > 1, and Theorem 12 without the Möbius factor.

review:
  status: "agent-reviewed"
  reviewers:
    - "Independent referee agents (reviews/rv1, rv2, rv3, rv4)"
  notes: >-
    Definitions, statements and proof documents were reviewed by agents. The few statements added or changed
    in answer to the reviews were not reviewed again. The main statements are checked by lake comparator
    against the self-contained ContractiveBergmanChallenge.lean.

alignment:
  namespace: "ContractiveBergman"
  note: "Definitions: ContractiveBergman/Defs.lean and ContractiveBergman/Variational.lean. Correspondence with the paper: README.md."

acknowledgements: >-
  Mathlib; Tau Ceti (TauCetiProject); leanprover/comparator; the formalization.yaml schema of the
  mathlib-initiative.
'''
WALL = open("scripts/wall_time.txt").read().strip() if glob.glob("scripts/wall_time.txt") else "about 5 hours"
body = "".join(f'''    - declaration: "{t}"
      file: "{where(t)}"
      sorry_count: 0
      axioms: ["propext", "Classical.choice", "Quot.sound"]
      comparator_config: "comparator/config.json"
      literature_dependencies: []
''' for t in T)
open("formalization.yaml", "w", encoding="utf-8").write(HEAD + body + TAIL.replace("@WALL@", WALL))
print(len(T), "theorems", len(files), "files", lines, "lines")
