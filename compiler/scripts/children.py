"""Programs that are run for a check, and that end with it: when they take too long, and when the check itself is interrupted."""
import os
import signal
import subprocess
import threading

_running, _lock, _starting, _stopped = set(), threading.RLock(), False, None


def _end(process):
    """It and all that it started."""
    if process.poll() is not None:
        return
    try:
        if os.name == "nt":
            subprocess.run(["taskkill", "/T", "/F", "/PID", str(process.pid)], capture_output=True)
        else:
            os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def _leave_if_stopped():
    if _stopped is not None:
        raise SystemExit(128 + _stopped)


def run(command, seconds=None, **kw):
    """What it said, as subprocess.run; None when it took longer than that."""
    global _starting
    with _lock:
        _leave_if_stopped()
        _starting = True
        process = subprocess.Popen([str(c) for c in command], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=os.name != "nt", **kw)
        _running.add(process)
        _starting = False
    try:
        _leave_if_stopped()
        out, err = process.communicate(timeout=seconds)
        return subprocess.CompletedProcess(process.args, process.returncode, out, err)
    except subprocess.TimeoutExpired:
        return None
    finally:
        _end(process)
        process.communicate()
        with _lock:
            _running.discard(process)


def end_with_us():
    """From now on a signal that ends this process ends those too, and lets it put away its files."""
    def stop(number, _):
        global _stopped
        with _lock:
            if _stopped is not None:
                return
            _stopped = number
            for process in _running:
                _end(process)
            # One that is being started now ends as soon as it is known which it is.
            if not _starting:
                raise SystemExit(128 + number)

    for name in ("SIGINT", "SIGTERM", "SIGHUP", "SIGBREAK"):
        if hasattr(signal, name):
            signal.signal(getattr(signal, name), stop)
