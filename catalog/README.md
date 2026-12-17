# Updating the research index

Add one entry to [the catalog](research.json) when publishing a project in Research. Use the project directory, its public title and release date, and links to any DOI, original release, or downloads. Add new disciplines as needed and use the corresponding directory name.

## Featured research

Review the complete public catalog whenever a work is published or substantially revised. Select five to eight works across the catalog, weighing the scientific importance and standing of the original problem, the novelty, scope and completeness of the contribution, and how readers can verify it. Consider both breakthroughs on classical conjectures and open problems and theories or methods with wider applications.

Record each selection in the featured list with its project path, a short title, and one sentence stating the result and its scope.

Include only material cleared for public release. Keep existing project paths, citation links, and original releases available when publishing a revision.

Run `python3 tools/render_index.py` to preview the homepage, full index, and discipline pages. After a push to `main`, the research index workflow updates those pages from the catalog.
