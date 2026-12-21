# Updating the research index

Add one entry to [the catalog](research.json) when publishing a project in Research. Use the project directory, its public title and release date, and links to any DOI, original release, or downloads. Add new disciplines as needed and use the corresponding directory name. Give each project README a direct link to the paper PDF, available source, and citation information. Prefer `citation.bib` for new BibTeX files; keep existing citation filenames and project paths stable. Use `lean/`, `lean-*/`, or `formalization/` for formalization packages, with scope and replay instructions in the package README.

## Featured research

Review the complete public catalog whenever a work is published or substantially revised. Select ten to fifteen works across the catalog, weighing the scientific importance and standing of the original problem, the novelty, scope and completeness of the contribution, and how readers can verify it. Consider both breakthroughs on classical conjectures and open problems and theories or methods with wider applications.

Record each selection in the featured list with its project path, a short title, and one sentence stating the result and its scope.

Include only material cleared for public release. Keep existing project paths, citation links, and original releases available when publishing a revision.

Run `python3 tools/render_index.py` to preview the homepage, full index, discipline pages, and formalization inventory. The renderer verifies local project README links and direct PDF access, and discovers formalization directories automatically; the inventory does not certify full-paper coverage. After a push to `main`, the research index workflow updates those pages from the catalog.
