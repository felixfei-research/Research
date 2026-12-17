# Updating the research index

Add one entry to [the catalog](research.json) when publishing a project in Research. Use the project directory, its public title and release date, and links to any DOI, original release, or downloads. Add new disciplines as needed and use the corresponding directory name. To feature a project on the homepage, add its path, a short title, and a one-sentence description to the featured list.

Keep Featured research to a small set of results that resolve a clearly stated problem or substantially extend a known result. Check the original statement against the scope of the public proof and the evidence readers can use to verify it.

Include only material cleared for public release. Keep existing project paths, citation links, and original releases available when publishing a revision.

Run `python3 tools/render_index.py` to preview the homepage, full index, and discipline pages. After a push to `main`, the research index workflow updates those pages from the catalog.
