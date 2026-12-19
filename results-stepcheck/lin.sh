#!/bin/bash
# the new check with -lregular2 and -lstack (the default, -lregular, is the baseline run) on every old folder (not disk), and on disk with a time limit
export PATH=~/mcrl2/root/usr/bin:~/.cargo/bin:$PATH LD_LIBRARY_PATH=~/mcrl2/root/usr/lib
for L in regular2 stack; do O=~/stepcheck/lin-$L.txt; : > $O
  for f in ~/stepcheck/models/sync/*/faces.txt; do d=$(dirname $f); [ "$(basename $d)" = disk ] && t=120 || t=900
    s=$(date +%s%N); CHECK_SMALL_LIN=$L timeout $t python3 ~/stepcheck/new/small/check_small.py $d >> $O 2>&1; echo "## $(basename $d) exit=$? ms=$(( ($(date +%s%N)-s)/1000000 ))" >> $O; done; done
echo DONE > ~/stepcheck/lin.done
