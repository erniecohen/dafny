#!/usr/bin/env python3
"""Count verifier transport events while forwarding the original byte streams.

Invoked by the differential runner. Solver stdout and stderr are inherited so
the probe cannot rewrite an answer. The toolchain version probe is passed
through directly.
"""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

CHECK = re.compile(rb'^\s*\(\s*check-sat(?:-assuming)?(?=[\s)])')


def main(kind, directory, command):
    if kind == 'solver' and '-in' not in command:
        os.execv(command[0], command)
    path = Path(directory, f'{kind}-{os.getpid()}')
    pending = path.with_suffix('.pending')
    pending.touch()
    start = time.monotonic()
    process = subprocess.Popen(command, stdin=subprocess.PIPE)
    # The client can wait for EOF on the real solver's output before closing
    # our input. Leave the real process as the sole writer on the output pipe.
    os.close(sys.stdout.fileno())
    size = checks = 0
    try:
        with process.stdin as sink, pending.open('a', encoding='utf-8', buffering=1) as progress:
            for line in sys.stdin.buffer:
                if kind == 'solver':
                    size += len(line)
                    check = bool(CHECK.match(line))
                else:
                    size += len(json.loads(line)['Source'].encode('utf-8'))
                    check = False
                sink.write(line)
                sink.flush()
                if check or kind == 'worker':
                    checks += check
                    progress.write(f'{checks} {size}\n')
    except BrokenPipeError:
        # The real process already stopped consuming requests. Its output and
        # exit code still determine the result.
        pass
    finally:
        code = process.wait()
    report = {'parent_pid': os.getppid(), 'child_pid': process.pid, 'seconds': time.monotonic() - start,
              'input_bytes': size, 'checks': checks, 'exit': code}
    receipt = path.with_suffix('.tmp')
    receipt.write_text(json.dumps(report), encoding='utf-8')
    receipt.replace(path.with_suffix('.json'))
    pending.unlink()
    return code


if __name__ == '__main__':
    sys.exit(main(sys.argv[1], sys.argv[2], sys.argv[3:]))
