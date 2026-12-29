"""Runs a command so that it cannot fill the memory of the computer.

    bounded.py [--gb 8] <command> [argument]...

The bound is on the command and everything it starts, together. When it is passed, the biggest of them is stopped, the others go
on, and a line on the error output says which: whoever started that one sees it end by signal 9, and must not count it as a result.
At the end, with whatever way it ends, nothing it started is left running. Ends as the command does; with 3 when something was stopped.
"""
import ctypes, os, signal, subprocess, sys, time

NOT_FINISHED = 'not finished: memory'
EVERY = 0.2  # seconds between two looks
MARK = 'BOUNDED_BY'  # in the environment of what it starts: its own process
SYSTEM = ctypes.CDLL('/usr/lib/libproc.dylib')


def needed():
    """For a script whose runs are heavy: it does not begin unless this program watches it."""
    if not os.environ.get(MARK, '').isdigit() or not size(int(os.environ[MARK])):
        sys.exit(f'{os.path.basename(sys.argv[0])}: a heavy run, only under scripts/bounded.py: python3 {os.path.abspath(__file__)} python3 {" ".join(sys.argv)}')


def size(pid):
    """Bytes, with those that the system has compressed or swapped out, which `ps` leaves out. 0 for one that has ended."""
    usage = (ctypes.c_uint64 * 64)()  # rusage_info_v0: 16 bytes of name, then numbers; the eighth is ri_phys_footprint
    return usage[9] if SYSTEM.proc_pid_rusage(pid, 0, ctypes.byref(usage)) == 0 else 0


def was_stopped(code):
    """Whether a process that ended so was stopped from outside, as this program does: what it said is no result."""
    return code == -signal.SIGKILL


def started_by(command, known):
    """The command, those already known, all that descend from them, and all of the command's group: one whose parent has ended
    is below nobody, but it is still in the group."""
    lines = subprocess.run(['ps', '-axo', 'pid=,ppid=,pgid='], capture_output=True, text=True).stdout.split('\n')
    children, group = {}, set()
    for pid, parent, of in (map(int, l.split()) for l in lines if l.strip()):
        children.setdefault(parent, []).append(pid)
        if of == command:
            group.add(pid)
    found, todo = set(), [command, *known, *group]
    while todo:
        pid = todo.pop()
        if pid not in found:
            found.add(pid)
            todo += children.get(pid, [])
    return found


def stop(pid):
    try:
        os.kill(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def watch(command, most):
    """Whether something was stopped, and how the command ended."""
    process, stopped, known = subprocess.Popen(command, start_new_session=True, env={**os.environ, MARK: str(os.getpid())}), False, set()
    try:
        while process.poll() is None:
            known = {p for p in started_by(process.pid, known) if size(p)}
            sizes = {p: size(p) for p in known}
            if sum(sizes.values()) > most:
                biggest = max(sizes, key=sizes.get)
                print(f'bounded: together over {most / 2**30:g} GB; stopped {biggest}, {sizes[biggest] / 2**30:.1f} GB', file=sys.stderr, flush=True)
                stop(biggest)
                stopped = True
            time.sleep(EVERY)
    finally:
        for pid in started_by(process.pid, {p for p in known if size(p)}):
            stop(pid)
    return stopped, process.returncode


def main(args):
    most = 8.0
    if args[:1] == ['--gb']:
        most, args = float(args[1]), args[2:]
    if not args:
        sys.exit(__doc__)
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    stopped, code = watch(args, most * 2**30)
    sys.exit(3 if stopped else code if code >= 0 else 128 - code)


if __name__ == '__main__':
    main(sys.argv[1:])
