#!/usr/bin/env python3
"""`prove` over many roles: prove_roles.py <compiler> <folder for what it says> <role folder>...

Two at a time. A line for each role: its last line, how it ended, or that it was not finished. Ends with 1 where one was not finished."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import bounded

bounded.needed()


def main():
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    ours, out, roles = sys.argv[1], sys.argv[2], sys.argv[3:]
    os.makedirs(out, exist_ok=True)

    def one(role):
        name = '__'.join(role.rstrip('/').split('/')[-2:])
        p = subprocess.run([ours, 'prove', role], capture_output=True)
        open(f'{out}/{name}', 'wb').write(p.stdout + b'\0' + p.stderr)
        if bounded.was_stopped(p.returncode):
            return False, f'{name}: {bounded.NOT_FINISHED}'
        lines = p.stdout.decode(errors='replace').strip().split('\n')
        return True, f'{name}: {p.returncode} {lines[-1][:160]}'

    with ThreadPoolExecutor(2) as pool:
        all_done = True
        for done, line in pool.map(one, roles):
            all_done &= done
            print(line, flush=True)
    return not all_done


if __name__ == '__main__':
    sys.exit(main())
