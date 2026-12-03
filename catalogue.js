(() => {
  "use strict";
  const repo = "https://github.com/grantaj/math";
  const list = document.getElementById("papers");
  const search = document.getElementById("search");
  const subject = document.getElementById("subject");
  const count = document.getElementById("count");
  const empty = document.getElementById("empty");
  const status = document.getElementById("catalogue-status");
  const normalize = value => value.normalize("NFD").replace(/[\u0300-\u036f]/g, "").toLowerCase();
  const dateFormat = new Intl.DateTimeFormat("en-GB", { day: "numeric", month: "long", year: "numeric", timeZone: "UTC" });

  function element(tag, text, className) {
    const node = document.createElement(tag);
    if (text) node.textContent = text;
    if (className) node.className = className;
    return node;
  }

  function link(text, href, className) {
    const node = element("a", text, className);
    node.href = href;
    return node;
  }

  function relativePath(path) {
    if (typeof path !== "string" || !path || path.split("/").some(part => !part || part === "." || part === ".." || /[\\?#:\u0000-\u001f]/.test(part))) {
      throw new Error("Invalid relative publication path: " + path);
    }
    return path.split("/").map(encodeURIComponent).join("/");
  }

  function prepare(records) {
    if (!Array.isArray(records)) throw new Error("Expected a catalogue array");
    const slugs = new Set();
    for (const record of records) {
      for (const key of ["slug", "title", "date", "subject", "summary", "pdf"]) {
        if (typeof record[key] !== "string" || !record[key].trim()) throw new Error("Missing publication field: " + key);
      }
      if (!/^[a-z0-9]+(?:-[a-z0-9]+)*$/.test(record.slug) || slugs.has(record.slug)) throw new Error("Invalid or duplicate slug: " + record.slug);
      slugs.add(record.slug);
      const date = new Date(record.date + "T00:00:00Z");
      if (!/^\d{4}-\d{2}-\d{2}$/.test(record.date) || !Number.isFinite(date.getTime()) || date.toISOString().slice(0, 10) !== record.date) throw new Error("Invalid date: " + record.date);
      relativePath(record.pdf);
      if (record.verification !== undefined && typeof record.verification !== "string") throw new Error("Invalid verification note");
      if (record.links !== undefined && !Array.isArray(record.links)) throw new Error("Invalid companion links");
      for (const item of record.links || []) {
        if (typeof item.label !== "string" || !item.label.trim() || (item.type !== undefined && item.type !== "directory")) throw new Error("Invalid companion link");
        relativePath(item.path);
      }
    }
    return [...records].sort((a, b) => b.date.localeCompare(a.date) || a.title.localeCompare(b.title));
  }

  function render(record) {
    const base = "papers/" + record.slug;
    const pdf = base + "/" + relativePath(record.pdf);
    const article = element("article", "", "paper");
    article.id = record.slug;
    const meta = element("div", "", "meta");
    const time = element("time", dateFormat.format(new Date(record.date + "T00:00:00Z")));
    time.dateTime = record.date;
    meta.append(time, element("span", record.subject));
    const heading = element("h3");
    heading.append(link(record.title, pdf));
    article.append(meta, heading, element("p", record.summary, "summary"));
    if (record.verification) article.append(element("p", record.verification, "verification"));
    const links = element("div", "", "links");
    links.append(link("Read paper (PDF)", pdf, "primary"), link("Project & build instructions", repo + "/tree/main/" + base));
    for (const item of record.links || []) {
      const kind = item.type === "directory" ? "tree" : "blob";
      links.append(link(item.label, repo + "/" + kind + "/main/" + base + "/" + relativePath(item.path)));
    }
    links.append(link("Permalink", "#" + record.slug));
    article.append(links);
    return article;
  }

  function show(records) {
    const papers = prepare(records).map(record => {
      const node = render(record);
      return { record, node, searchable: normalize(node.textContent) };
    });
    list.replaceChildren(...papers.map(paper => paper.node));
    const subjects = [...new Set(papers.map(paper => paper.record.subject))].sort((a, b) => a.localeCompare(b));
    for (const name of subjects) {
      const option = element("option", name);
      option.value = name;
      subject.append(option);
    }
    const showSearch = papers.length >= 4;
    const showSubject = subjects.length > 1;
    document.getElementById("search-panel").hidden = !showSearch && !showSubject;
    document.getElementById("search-field").hidden = !showSearch;
    document.getElementById("subject-field").hidden = !showSubject;
    function filter() {
      const terms = normalize(search.value).trim().split(/\s+/).filter(Boolean);
      let visible = 0;
      for (const paper of papers) {
        const match = (!subject.value || paper.record.subject === subject.value) && terms.every(term => paper.searchable.includes(term));
        paper.node.hidden = !match;
        if (match) visible++;
      }
      count.textContent = visible === papers.length ? visible + (visible === 1 ? " publication" : " publications") : visible + " of " + papers.length + " publications";
      empty.textContent = papers.length ? "No publications match your search." : "No publications have been added yet.";
      empty.hidden = visible !== 0;
    }
    search.addEventListener("input", filter);
    subject.addEventListener("change", filter);
    filter();
    status.hidden = true;
    const target = document.getElementById(location.hash.slice(1));
    if (target && target.classList.contains("paper")) target.scrollIntoView();
  }

  fetch("catalogue.json")
    .then(response => {
      if (!response.ok) throw new Error("Catalogue HTTP " + response.status);
      return response.json();
    })
    .then(show)
    .catch(error => {
      console.error(error);
      status.replaceChildren(document.createTextNode("The catalogue could not be loaded. Browse the "), link("papers on GitHub", repo + "/tree/main/papers"), document.createTextNode(" instead."));
    });
})();
