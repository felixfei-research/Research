# Research catalog

Each project has one entry in [research.json](research.json): its path, concise result-first title, one-sentence contribution, date and available release links. Project READMEs provide the result, scope, attribution and direct links to papers, sources, citations and verification materials.

Use “Proof of …” for resolved named conjectures, “Counterexample to …” for refutations, and precise theorem statements for other work. Identify significant restrictions and credit prior results. Keep manuscript titles, formal author names, citations, and release history intact. In the repository introduction, use Felix Fei and OpenAI Astra.

## Featured research

Choose ten to fifteen publicly cleared results for an academic reader's first impression. Rank by scholarly importance, recognition, novelty, scope and completeness, not publication date, discipline or Lean coverage. A prior unproved announcement need not exclude a result, but disclose it and avoid unsupported priority claims. Do not present special cases as full solutions.

## Publishing

Keep project paths and releases stable. Each project README must link directly to its PDF; use `citation.bib` for new citations and `lean/`, `lean-*/` or `formalization/` for verification packages. Describe what was checked rather than claiming whole-paper formalization.

Run `python3 tools/render_index.py` to regenerate the homepage, catalog, discipline pages and formalization inventory. The workflow checks project links and regenerates the index on pushes to main.
