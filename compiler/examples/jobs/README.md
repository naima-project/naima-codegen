# A job scheduler

Order, priority, retry, timeout, cancellation and limits are all in the model. The Rust and the JavaScript around it do the
work of the jobs and show what happens; they decide nothing.

    jobs.mcrl2            the desk that makes jobs, and the whole put together
    model/types, limits   the words; 2 workers, 3 tries, 5 ticks a try
    model/queue, clock    who runs next; what time it is
    model/life, job       a job: in line, running, retried, its verdict; one attempt per try, made when asked
    model/attempt         what runs a try, beside its watchdog
    app/                  one crate: the command line, and the module for the page
    web/                  the page and its glue
    closed/               one job, or two, without the families, for the mCRL2 tools

A job hears `add PRIORITY WORK`, `cancel JOB`, `finished JOB ATTEMPT OK` and `tick`. It says `start JOB ATTEMPT` (do the
work), `ended` and `closed`; `status JOB` and `line` are questions.

## Run

    ./build.sh                               # needs the wasm32-unknown-unknown target
    app/target/release/jobs --demo           # four jobs on threads: done, retried, timed out, cancelled
    app/target/release/jobs                  # add 2 0 | cancel 1 | quit     (work: 0 quick, 1 flaky, 2 stuck, 3 long)
    python3 -m http.server -d web 8000       # then http://localhost:8000
    python3 ../../scripts/accept_jobs.py     # all checks, under a minute

## Checked

- `--demo` ends with the verdicts and numbers of tries that it must.
- The module under node, with a clock turned by hand, and the command line on the same inputs commit the same steps.
- In the closed models: no deadlock and every job can still end; one verdict; never more tries than the limit, none twice;
  no `done` after a cancellation; with one worker no two jobs run. Two planted mistakes are caught.

The page was tried by hand in a browser. Not checked: the families themselves (the model checker sees jobs made beforehand).
