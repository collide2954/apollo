use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

#[must_use]
pub fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            other => out.push(other),
        }
    }
    out
}

fn strong(text: &str) -> String {
    let parts: Vec<&str> = text.split("**").collect();
    if parts.len().is_multiple_of(2) {
        return text.to_owned();
    }
    parts
        .iter()
        .enumerate()
        .map(|(idx, part)| {
            if idx % 2 == 1 {
                format!("<strong>{part}</strong>")
            } else {
                (*part).to_owned()
            }
        })
        .collect()
}

#[must_use]
pub fn inline(text: &str) -> String {
    let parts: Vec<&str> = text.split('`').collect();
    if parts.len().is_multiple_of(2) {
        return strong(&escape(text));
    }
    parts
        .iter()
        .enumerate()
        .map(|(idx, part)| {
            if idx % 2 == 1 {
                format!("<code>{}</code>", escape(part))
            } else {
                strong(&escape(part))
            }
        })
        .collect()
}

#[must_use]
pub fn slug(text: &str) -> String {
    let mut out = String::new();
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if ch == ' ' || ch == '-' {
            out.push('-');
        }
    }
    out
}

fn heading(line: &str) -> Option<(usize, &str)> {
    let level = line.chars().take_while(|&ch| ch == '#').count();
    let rest = line[level..].strip_prefix(' ')?;
    (1..=6).contains(&level).then_some((level, rest))
}

fn ordered_item(line: &str) -> Option<&str> {
    let digits = line.chars().take_while(char::is_ascii_digit).count();
    if digits == 0 {
        return None;
    }
    line[digits..].strip_prefix(". ")
}

fn cells(line: &str) -> Vec<String> {
    let trimmed = line.trim().trim_start_matches('|').trim_end_matches('|');
    trimmed.split('|').map(|cell| inline(cell.trim())).collect()
}

fn table(rows: &[&str]) -> String {
    let mut html = String::from("<table>\n<thead><tr>");
    for cell in rows.first().map_or_else(Vec::new, |r| cells(r)) {
        let _ = write!(html, "<th>{cell}</th>");
    }
    html.push_str("</tr></thead>\n<tbody>\n");
    for row in rows.iter().skip(2) {
        html.push_str("<tr>");
        for cell in cells(row) {
            let _ = write!(html, "<td>{cell}</td>");
        }
        html.push_str("</tr>\n");
    }
    html.push_str("</tbody>\n</table>\n");
    html
}

#[derive(PartialEq, Eq)]
enum Block {
    None,
    Paragraph,
    Bullets,
    Numbers,
}

struct Renderer {
    html: String,
    block: Block,
    paragraph: Vec<String>,
}

impl Renderer {
    fn close(&mut self) {
        match self.block {
            Block::None => {}
            Block::Paragraph => {
                let text = self.paragraph.join(" ");
                let _ = writeln!(self.html, "<p>{text}</p>");
                self.paragraph.clear();
            }
            Block::Bullets => self.html.push_str("</ul>\n"),
            Block::Numbers => self.html.push_str("</ol>\n"),
        }
        self.block = Block::None;
    }

    fn item(&mut self, kind: Block, text: &str) {
        if self.block != kind {
            self.close();
            self.html.push_str(if kind == Block::Bullets {
                "<ul>\n"
            } else {
                "<ol>\n"
            });
            self.block = kind;
        }
        let _ = writeln!(self.html, "<li>{}</li>", inline(text));
    }
}

#[must_use]
pub fn markdown_to_html(markdown: &str) -> String {
    let lines: Vec<&str> = markdown.lines().collect();
    let mut out = Renderer {
        html: String::new(),
        block: Block::None,
        paragraph: Vec::new(),
    };
    let mut idx = 0;
    while idx < lines.len() {
        let line = lines[idx];
        idx += 1;
        if let Some(lang) = line.strip_prefix("```") {
            out.close();
            let mut code = Vec::new();
            while idx < lines.len() && !lines[idx].starts_with("```") {
                code.push(lines[idx]);
                idx += 1;
            }
            idx += 1;
            let class = if lang.is_empty() { "text" } else { lang };
            let _ = writeln!(
                out.html,
                "<pre><code class=\"language-{class}\">{}</code></pre>",
                escape(&code.join("\n"))
            );
        } else if line.starts_with('|') {
            out.close();
            let start = idx - 1;
            while idx < lines.len() && lines[idx].starts_with('|') {
                idx += 1;
            }
            out.html.push_str(&table(&lines[start..idx]));
        } else if let Some((level, text)) = heading(line) {
            out.close();
            let _ = writeln!(
                out.html,
                "<h{level} id=\"{}\">{}</h{level}>",
                slug(text),
                inline(text)
            );
        } else if let Some(text) = line.strip_prefix("- ") {
            out.item(Block::Bullets, text);
        } else if let Some(text) = ordered_item(line) {
            out.item(Block::Numbers, text);
        } else if line.trim().is_empty() {
            out.close();
        } else {
            if out.block != Block::Paragraph {
                out.close();
                out.block = Block::Paragraph;
            }
            out.paragraph.push(inline(line.trim()));
        }
    }
    out.close();
    out.html
}

#[must_use]
pub fn title_of(markdown: &str) -> String {
    markdown
        .lines()
        .find_map(|line| line.strip_prefix("# "))
        .unwrap_or("Apollo")
        .to_owned()
}

#[must_use]
pub fn page(title: &str, body: &str, prefix: &str) -> String {
    format!(
        "<!DOCTYPE html>
<html lang=\"en\">
<head>
  <meta charset=\"utf-8\">
  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">
  <title>{title} — Apollo</title>
  <link rel=\"stylesheet\" href=\"{prefix}styles.css\">
</head>
<body>
  <header class=\"site-header\">
    <div class=\"container header-inner\">
      <a class=\"brand\" href=\"{prefix}index.html\">APOLLO</a>
      <nav class=\"nav\" aria-label=\"Primary\">
        <a href=\"{prefix}index.html#tour\">Tour</a>
        <a href=\"{prefix}index.html#playground\">Playground</a>
        <a href=\"{prefix}docs/index.html\">Docs</a>
        <a href=\"{prefix}changelog.html\">Changelog</a>
      </nav>
    </div>
  </header>
  <main class=\"container doc\">
{body}  </main>
</body>
</html>
",
        title = escape(title)
    )
}

fn markdown_files(dir: &Path) -> io::Result<Vec<PathBuf>> {
    let mut files: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "md"))
        .collect();
    files.sort();
    Ok(files)
}

pub fn build_site(root: &Path) -> io::Result<Vec<PathBuf>> {
    let out_dir = root.join("website").join("docs");
    fs::create_dir_all(&out_dir)?;
    let mut written = Vec::new();
    let mut index = String::from("<h1>Documentation</h1>\n<ul class=\"doc-index\">\n");
    for path in markdown_files(&root.join("docs"))? {
        let markdown = fs::read_to_string(&path)?;
        let title = title_of(&markdown);
        let stem = path
            .file_stem()
            .map_or_else(String::new, |s| s.to_string_lossy().into_owned());
        let target = out_dir.join(format!("{stem}.html"));
        fs::write(&target, page(&title, &markdown_to_html(&markdown), "../"))?;
        let _ = writeln!(
            index,
            "<li><a href=\"{stem}.html\">{}</a></li>",
            escape(&title)
        );
        written.push(target);
    }
    index.push_str("</ul>\n");
    let index_path = out_dir.join("index.html");
    fs::write(&index_path, page("Documentation", &index, "../"))?;
    written.push(index_path);
    let changelog = fs::read_to_string(root.join("CHANGELOG.md"))?;
    let changelog_path = root.join("website").join("changelog.html");
    fs::write(
        &changelog_path,
        page("Changelog", &markdown_to_html(&changelog), ""),
    )?;
    written.push(changelog_path);
    Ok(written)
}

#[cfg(test)]
mod tests {
    use std::process::ExitCode;

    use super::{build_site, escape, inline, markdown_to_html, page, slug, title_of};

    #[test]
    fn escapes_html_and_renders_inline_code_and_bold() {
        assert_eq!(escape("a<b>&\"c\""), "a&lt;b&gt;&amp;&quot;c&quot;");
        assert_eq!(
            inline("use `a<b>` and **bold** text"),
            "use <code>a&lt;b&gt;</code> and <strong>bold</strong> text"
        );
        assert_eq!(inline("an `open tick"), "an `open tick");
        assert_eq!(inline("a **lone star"), "a **lone star");
        assert_eq!(
            inline("**x** `**y**`"),
            "<strong>x</strong> <code>**y**</code>"
        );
        assert_eq!(slug("Kernel Rules: 2-Step"), "kernel-rules-2-step");
    }

    #[test]
    fn renders_blocks_lists_tables_and_code() {
        let md = "# Title\n\nFirst line\nsecond line.\n- one\n- `two`\n\n1. first\n12. second\n## Sub head\n| A | B |\n| --- | --- |\n| `x` | y |\nAfter.\n```apollo\nfn f() -> Nat { zero }\nx < y\n```\n```\nplain\n```\n#no space\n####### seven";
        let expected = "<h1 id=\"title\">Title</h1>\n<p>First line second line.</p>\n<ul>\n<li>one</li>\n<li><code>two</code></li>\n</ul>\n<ol>\n<li>first</li>\n<li>second</li>\n</ol>\n<h2 id=\"sub-head\">Sub head</h2>\n<table>\n<thead><tr><th>A</th><th>B</th></tr></thead>\n<tbody>\n<tr><td><code>x</code></td><td>y</td></tr>\n</tbody>\n</table>\n<p>After.</p>\n<pre><code class=\"language-apollo\">fn f() -&gt; Nat { zero }\nx &lt; y</code></pre>\n<pre><code class=\"language-text\">plain</code></pre>\n<p>#no space ####### seven</p>\n";
        assert_eq!(markdown_to_html(md), expected);
        assert_eq!(
            markdown_to_html("- a\n1. b\n- c"),
            "<ul>\n<li>a</li>\n</ul>\n<ol>\n<li>b</li>\n</ol>\n<ul>\n<li>c</li>\n</ul>\n"
        );
        assert_eq!(
            markdown_to_html("text\n- item"),
            "<p>text</p>\n<ul>\n<li>item</li>\n</ul>\n"
        );
        assert_eq!(
            markdown_to_html("1.5 is not a list"),
            "<p>1.5 is not a list</p>\n"
        );
        assert_eq!(title_of("intro\n# Real Title\n# Other"), "Real Title");
        assert_eq!(title_of("no heading"), "Apollo");
    }

    #[test]
    fn wraps_pages_and_builds_the_site() {
        let html = page("A <B>", "<p>x</p>\n", "../");
        assert!(html.contains("<title>A &lt;B&gt; — Apollo</title>"));
        assert!(html.contains("href=\"../styles.css\""));
        assert!(html.contains("<main class=\"container doc\">\n<p>x</p>\n  </main>"));

        let dir = std::env::temp_dir().join(format!("apollo-site-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        assert!(std::fs::create_dir_all(dir.join("docs")).is_ok());
        assert!(std::fs::write(dir.join("docs").join("b.md"), "# Beta\nText.").is_ok());
        assert!(std::fs::write(dir.join("docs").join("a.md"), "# Alpha\n- item").is_ok());
        assert!(std::fs::write(dir.join("docs").join("skip.txt"), "no").is_ok());
        assert!(std::fs::write(dir.join("CHANGELOG.md"), "# Changelog\n## [1.0]").is_ok());
        let written = build_site(&dir);
        let read = |p: &[&str]| {
            std::fs::read_to_string(p.iter().fold(dir.clone(), |acc, s| acc.join(s)))
                .unwrap_or_default()
        };
        let names: Vec<String> = written
            .unwrap_or_default()
            .iter()
            .filter_map(|p| p.file_name().map(|n| n.to_string_lossy().into_owned()))
            .collect();
        assert_eq!(names, ["a.html", "b.html", "index.html", "changelog.html"]);
        assert!(read(&["website", "docs", "a.html"]).contains("<li>item</li>"));
        let index = read(&["website", "docs", "index.html"]);
        assert!(index.contains(
            "<li><a href=\"a.html\">Alpha</a></li>\n<li><a href=\"b.html\">Beta</a></li>"
        ));
        let changelog = read(&["website", "changelog.html"]);
        assert!(
            changelog.contains("<h2 id=\"10\">[1.0]</h2>")
                && changelog.contains("href=\"styles.css\"")
        );

        let mut out = Vec::new();
        let mut err = Vec::new();
        assert_eq!(
            crate::run(["xtask", "site"], &dir, &mut out, &mut err, |_, _| Ok(())),
            ExitCode::SUCCESS
        );
        assert_eq!(String::from_utf8_lossy(&out), "site wrote 4 pages\n");
        assert!(std::fs::remove_file(dir.join("CHANGELOG.md")).is_ok());
        assert_eq!(
            crate::run(["xtask", "site"], &dir, &mut out, &mut err, |_, _| Ok(())),
            ExitCode::FAILURE
        );
        assert!(String::from_utf8_lossy(&err).starts_with("site io error: "));
        let _ = std::fs::remove_dir_all(&dir);
        assert!(build_site(&dir.join("missing")).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
