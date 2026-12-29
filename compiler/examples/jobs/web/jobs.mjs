// The glue between the compiled scheduler and whoever hosts it. It carries inputs in and steps out, does the work with timers,
// and keeps what to show. Every decision is the model's.
export const KINDS = [
  { name: 'quick', ms: 2000, bad: 0 },
  { name: 'flaky (fails once)', ms: 2500, bad: 1 },
  { name: 'stuck (times out)', ms: 60000, bad: 0 },
  { name: 'long', ms: 3500, bad: 0 },
];

export async function load(bytes) {
  const { instance } = await WebAssembly.instantiate(bytes, {});
  return instance.exports;
}

export class Scheduler {
  // `timers`: { setTimeout, clearTimeout }, so that a test can bring its own.
  constructor(wasm, timers, changed = () => {}) {
    this.wasm = wasm;
    this.timers = timers;
    this.changed = changed;
    this.jobs = new Map();
    this.line = [];
    this.work = new Map();
    this.inputs = [];
    this.steps = [];
  }

  add(priority, kind) { this.feed(0, priority, kind, 0, `add ${priority} ${kind}`); }
  cancel(job) { this.feed(1, job, 0, 0, `cancel ${job}`); }
  finished(job, attempt, ok) { this.feed(2, job, attempt, ok ? 1 : 0, `finished ${job} ${attempt} ${ok ? 1 : 0}`); }
  tick() { this.feed(3, 0, 0, 0, 'tick'); }

  feed(kind, a, b, c, words) {
    this.inputs.push(words);
    const length = this.wasm.jobs_feed(kind, a, b, c);
    const bytes = new Uint8Array(this.wasm.memory.buffer, this.wasm.jobs_text(), length);
    const events = [];
    for (const row of new TextDecoder().decode(bytes).split('\n')) {
      if (!row) continue;
      const [name, ...rest] = row.split(' ');
      if (name === '?') this.answer(rest);
      else {
        this.steps.push(row);
        events.push(row);
        this.effect(name, rest);
      }
    }
    this.changed(this, events);
  }

  answer([question, ...rest]) {
    if (question === 'line') this.line = rest.map(Number);
    else this.jobs.get(Number(rest[0])).phase = rest[1];
  }

  effect(name, rest) {
    const [k, a] = rest.map(Number);
    const job = this.jobs.get(k);
    if (name === 'born') this.jobs.set(k, { id: k, kind: a % KINDS.length, priority: 0, attempt: 0, phase: 'new', last: '' });
    else if (name === 'queued') job.priority = a;
    else if (name === 'start') {
      job.attempt = a;
      const kind = KINDS[job.kind];
      this.work.set(`${k} ${a}`, this.timers.setTimeout(() => this.finished(k, a, a > kind.bad), kind.ms));
    } else if (name === 'ended') {
      job.last = rest[2];
      this.timers.clearTimeout(this.work.get(`${k} ${a}`));
      this.work.delete(`${k} ${a}`);
    }
  }
}
