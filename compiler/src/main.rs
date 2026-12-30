//! The compiler, as a program: its commands.
use compiler::commands::*;
use compiler::Answer;
use std::io::Write;
use std::process::ExitCode;

/// A command: its name, how it is called, what it does, and the function that does it.
type Command = (&'static str, fn(&[String]) -> Answer, &'static str);

const COMMANDS: &[Command] = &[
    ("read", read::run, "read [--others] <folder or file>...   what is understood in each file, and what is not"),
    ("print", print::run, "print <file>                          the file written again, with every bracket"),
    ("check", check::run, "check [--alone] <file or role folder>...   names and sorts, and what the print would refuse; what each model is given from outside"),
    ("core", core::run, "core [--alone] <file or role folder>  the model with every name and sort resolved"),
    ("step", step::run, "step [--alone] <file or role folder>  each machine as a table of steps (STEP.md)"),
    ("linear", linear::run, "linear <role> <folder>                 the table of each machine as one linear process, Machine.table.mcrl2, and the model
        that it was made of, Machine.mcrl2, both within their world: scripts/table_against_mcrl2.py compares them"),
    ("prove", prove::run, "prove [--all] <file or role folder>   the questions of STEP.md about each machine: what is proved, refuted by a run, or
        undecided and what is missing; words that nobody takes; what is an answer; the facts. `--all`: the proved ones too"),
    ("rust", rust::run, "rust [--trial] [--bounds] <file or role folder> <folder>   a Rust module for each machine; with `--trial` a
        program that `compiler compare` can ask, with what is given from outside made up; `--bounds`: within its world
compiler rust --program [--source-root DIR] [--input ACTION]... [--ask ACTION]... [--wit NAMESPACE:NAME [--component]] [--joint] <root.mcrl2> <folder>
        a whole program into program.rs, and manifest.json, which tells it; `--ask`: an action whose last value answers a question;
        `--wit`: and program.wit, the same as a WIT package; `--component`: and component.rs, which implements it with program.rs;
        `--without indexes|parts|sharing`: one optimisation less, to be measured;
        `--joint`: silent steps are also offered together, and with others, as mCRL2 does (PROGRAM.md)
compiler rust --program --text [--source-root DIR] <root.mcrl2>   the text that is compiled, with each include in its place
compiler rust [--trial | --words] [--outside MODEL] <wiring> <folder>   one Rust module for a wiring, with its machines inside; what may stop a run is told, as `join` does.
        `--words`: with a module `words`, the other side of `compiler words`"),
    ("words", words::run, "words [--outside MODEL] <wiring> <folder>   words.ts: in TypeScript, what the code around a program says to it, hears from it and asks it, as bytes"),
    ("compare", compare::run, "compare <role> <folder> --bounds [--most N]   each machine's program (Machine.rs.bin, made with `rust --trial --bounds`)
        beside the interpreter, in every state of its small world
compiler compare <role> <folder> --runs N    the same (made without --bounds) on N runs of words made up, outside of its small world
compiler compare [--outside MODEL] <wiring> <folder> --runs N [--long N]    the same for a wiring, on N runs of events made up"),
    ("walk", walk::run, "walk [--start 'P(1, {})'] [--most N] [--joined FILE] <file or role folder>
        its transition system, in the format .aut, as the interpreter of CORE has it; and in FILE the whole model walked,
        for the mCRL2 tools. Each stop of the program is said on the error output. `--most`: no more states are left than N."),
    ("whole", whole::run, "whole [--outside MODEL] [--most N] [--open N] <wiring> <folder>   whole.mcrl2: the machines, the tables, the rows and the queue as one
        model, in which any event comes at any time; `--most`: no more than N of them; `--open`: only while fewer than N asks are open
compiler whole --runs N [--long N] [--outside MODEL] <wiring> <folder>   N runs of the interpreter, each beside a model in which only that comes"),
    ("join", join::run, "join [--outside MODEL] <wiring>       the machines of a wiring with their roles, its tables and its rows: what is wrong,
        what may stop a run, and how many of each there are. MODEL says what the wiring is given: its sorts and its maps"),
    ("measure", measure::run, "measure [--names] [--page NAME,..] [--outside MODEL] <wiring>   how much of the program is for the hand to do: what each
        number is, in WIRING.md. `--page`: the same for what is of these wirings inside, and for the rest"),
    ("play", play::run, "play [--outside MODEL] [--runs N] [--long N] [--show | --trace] <wiring>   a wiring run by the interpreter on N runs of events made up:
        each word that nothing takes, and each stop, with a shortest run that shows it. `--show`: all that happens;
        `--trace`: only that, a line for each run, as in queue/queue.mcrl2"),
];

const MORE: &str = "A role folder has spec.mcrl2, world.mcrl2 and faces.txt; `--alone` leaves the world out.
A file is known by its name: *.mcrl2, wiring.txt, faces.txt, store.txt, crate.txt.
Ends with 1 when something is not understood, with 2 when the command is wrong; `print` with 3 when it is refused as a whole; `check` with 3 when only refused.";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (text, code) = text::with_stack(|| run(&args)).unwrap_or_else(|wrong| (wrong.unwrap_or_else(help) + "\n", 2));
    // Who reads may stop reading: that is no fault.
    let _ = std::io::stdout().write_all(text.as_bytes());
    ExitCode::from(code)
}

fn run(args: &[String]) -> Answer {
    let (name, rest) = args.split_first().ok_or(None)?;
    let command = COMMANDS.iter().find(|c| c.0 == name).ok_or(None)?;
    command.1(rest)
}

fn help() -> String {
    let all: String = COMMANDS.iter().map(|c| format!("compiler {}\n", c.2)).collect();
    all + MORE
}
