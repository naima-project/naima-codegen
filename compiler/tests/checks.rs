//! The questions of `prove` on small models. In each, a line that ends with `%= refuted Pair` has that answer to that question,
//! and `%= lost word` is a word that nobody takes. Every other question is proved, and no other word is lost.
use std::collections::BTreeSet;

#[test]
fn every_verdict_where_it_is_wanted() {
    let mut kinds = BTreeSet::new();
    for d in std::fs::read_dir("tests/checks").unwrap().map(|d| d.unwrap().path()) {
        let text = std::fs::read_to_string(d.join("spec.mcrl2")).unwrap();
        let mut wanted: BTreeSet<(usize, String)> = BTreeSet::new();
        for (k, l) in text.lines().enumerate() {
            if let Some((_, w)) = l.split_once("%= ") {
                wanted.extend(w.split(", ").map(|w| (if w.starts_with("lost") { 0 } else { k + 1 }, w.trim().into())));
            }
        }
        let (out, _) = text::with_stack(|| compiler::commands::prove::role(&d, true).unwrap());
        assert!(!out.contains("PROVED AND REFUTED"), "{out}");
        let mut got = BTreeSet::new();
        for l in out.lines() {
            let v: Vec<&str> = l.split_whitespace().collect();
            match v[..] {
                [a @ ("refuted" | "undecided"), check, at, ..] => {
                    got.insert((at.split(':').nth(1).unwrap().parse().unwrap(), format!("{a} {check}")));
                }
                ["lost", w, ..] => {
                    got.insert((0, format!("lost {}", w.trim_matches(['`', ':']))));
                }
                ["proved", check, ..] => {
                    kinds.insert(format!("proved {check}"));
                }
                _ => {}
            }
        }
        assert_eq!(got, wanted, "{}\n{out}", d.display());
        kinds.extend(got.into_iter().map(|x| x.1));
    }
    for c in ["Pair", "Again", "Overlap", "Cover", "Partial", "Row", "Descent", "Rest"] {
        for v in ["proved", "refuted", "undecided"] {
            // A row that is not there stops nothing and an endless call has no end to be met: no run shows them.
            let met = !(v == "refuted" && matches!(c, "Row" | "Descent"));
            assert!(!met || kinds.contains(&format!("{v} {c}")), "no case for {v} {c}");
        }
    }
}
