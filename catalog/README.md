# Updating the research index

Add one entry to [the catalog](research.json) when publishing a project in Research. Use the project directory, its public title and release date, and links to any DOI, original release, or downloads. Add new disciplines as needed and use the corresponding directory name. Give each project README a direct link to the paper PDF, available source, and citation information. Prefer `citation.bib` for new BibTeX files; keep existing citation filenames and project paths stable. Use `lean/`, `lean-*/`, or `formalization/` for formalization packages, with scope and replay instructions in the package README.

## Featured research

Review the complete public catalog whenever a work is published or substantially revised. Treat Featured as an external academic reader’s first view of the research program. Select ten to fifteen of the strongest publicly cleared contributions and order them by scholarly importance, the international recognizability of the original problem or method, and the novelty, scope and completeness of the result. Consider both breakthroughs on classical problems and original theories or methods with broad applications. Do not allocate slots by discipline, publication date, DOI, or degree of Lean coverage; verification materials support credibility rather than determining academic rank. Defer results with unresolved material priority or scope questions from the featured list. A prior announcement without a publicly available proof is not by itself grounds for exclusion: acknowledge the announcement and any methodological debt, and avoid asserting priority without sufficient evidence. Do not imply that a qualified or special-case result resolves a broader problem.

Record each selection in the featured list with its project path, a short title, and one sentence stating the result and its scope.

Include only material cleared for public release. Keep existing project paths, citation links, and original releases available when publishing a revision.

Run `python3 tools/render_index.py` to preview the homepage, full index, discipline pages, and formalization inventory. The renderer verifies local project README links and direct PDF access, and discovers formalization directories automatically; the inventory does not certify full-paper coverage. After a push to `main`, the research index workflow updates those pages from the catalog.
